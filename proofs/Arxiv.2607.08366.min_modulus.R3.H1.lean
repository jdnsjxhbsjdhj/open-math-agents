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
lemma z4 (t:ℕ): ∑ k∈Finset.range t,2^k=2^t - 1:=by
 induction t with
 | zero=>simp
 | succ t iht=>
  rw[sum_range_succ,iht]
  have:1≤2^t:=Nat.one_le_two_pow
  rw[pow_succ];omega
abbrev SRow (α:Type*):=Finset α×Finset α
def z5 {α:Type*} [DecidableEq α] (R:Finset (SRow α)):Prop:=
 ∀ r∈R,∀ r' ∈R,r≠ r' →(r.1∩r'.2).Nonempty∧(r'.1∩r.2).Nonempty
def z6 {α:Type*} (r:SRow α):ℚ:=(1:ℚ) / (2:ℚ)^(#r.1+#r.2)
def z7 {α:Type*} (r:SRow α):ℚ:=(1:ℚ) / (Nat.choose (#r.1+#r.2) #r.1:ℚ)
theorem z8 {α:Type*} [DecidableEq α] :
 ∀ (n:ℕ) (E:Finset α),#E≤ n→
  ∀ R:Finset (SRow α),
   (∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→
   z5 R→
   ∑ r∈R,z7 r≤1:=by
 classical
 intro n;induction n with
 | zero=>
  intro E hE R hsub hcr;have a:E=∅:=card_eq_zero.mp (Nat.eq_zero_of_le_zero hE);subst a;by_cases hf:R.Nonempty
  · rcases hf with ⟨r,hr⟩
    have b:R={r}:=Finset.eq_singleton_iff_unique_mem.mpr ⟨hr,fun r' hr' =>by
     by_contra hne'
     have ⟨⟨x,hx⟩,_⟩:=hcr r hr r' hr' (Ne.symm hne');exact notMem_empty x ((hsub r hr).1 (mem_inter.mp hx).1)⟩
    rw[b,sum_singleton,z7,Finset.subset_empty.mp (hsub r hr).1,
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
    rw[b,sum_singleton,z7,hr1];simp
  push Not at hg
  have hEpos:(0:ℚ)<(#E:ℚ):=by
   exact_mod_cast card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr a)
  have c:∀ e∈E,∑ r∈R.filter (fun r=>e∉r.2),z7 (r.1.erase e,r.2)≤1:=by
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
   ∑ e∈E,∑ r∈R.filter (fun r=>e∉r.2),z7 (r.1.erase e,r.2)=
   (#E:ℚ)* ∑ r∈R,z7 r:=by
   have k :
    ∑ e∈E,∑ r∈R.filter (fun r=>e∉r.2),z7 (r.1.erase e,r.2)=
    ∑ r∈R,∑ e∈E\r.2,z7 (r.1.erase e,r.2):=by
    calc _ = ∑ e∈E,∑ r∈R,if e∉r.2 then z7 (r.1.erase e,r.2) else 0:=
            sum_congr rfl fun e _ => sum_filter _ _
      _ = ∑ r∈R,∑ e∈E,if e∉r.2 then z7 (r.1.erase e,r.2) else 0:=
            sum_comm
      _ = ∑ r∈R,∑ e∈E\r.2,z7 (r.1.erase e,r.2):=by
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
   rw[m,sum_union o];have p: ∑ e∈r.1,z7 (r.1.erase e,r.2)=
    (#r.1+#r.2:ℚ)*z7 r:=by
    have q:∀ e∈r.1,z7 (r.1.erase e,r.2)=
     (1:ℚ) / (Nat.choose (#r.1 - 1+#r.2) (#r.1 - 1):ℚ):=fun e he=>by
     simp[z7,card_erase_of_mem he]
    rw[sum_congr rfl q,sum_const,nsmul_eq_mul,z7];have hchoose_id:(#r.1:ℚ)*(Nat.choose (#r.1+#r.2) #r.1:ℚ)=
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
   have z: ∑ e∈E\(r.1∪r.2),z7 (r.1.erase e,r.2)=
    (#E - (#r.1+#r.2):ℚ)*z7 r:=by
    have q:∀ e∈E\(r.1∪r.2),z7 (r.1.erase e,r.2)=z7 r:=fun e he=>by
     have ha:e∉r.1:=fun h=>(mem_sdiff.mp he).2 (Finset.mem_union_left _ h);simp[erase_eq_of_notMem ha]
    rw[sum_congr rfl q,sum_const,nsmul_eq_mul];have hb:r.1∪r.2⊆E:=union_subset hr1E hr2E
    have hc:(#(E\(r.1∪r.2)):ℚ)=(#E:ℚ) - (#r.1+#r.2:ℚ):=by
     rw[Finset.card_sdiff_of_subset hb,card_union_of_disjoint hdisj];have hd:=card_le_card hb;rw[card_union_of_disjoint hdisj] at hd;rw[Nat.cast_sub hd,Nat.cast_add]
    rw[hc]
   rw[p,z];ring
  have hd:(#E:ℚ)* ∑ r∈R,z7 r≤(#E:ℚ):=by
   calc (#E:ℚ)* ∑ r∈R,z7 r
       = ∑ e∈E,∑ r∈R.filter (fun r=>e∉r.2),z7 (r.1.erase e,r.2):=j.symm
     _≤ ∑ _e∈E,(1:ℚ):=sum_le_sum c
     _ = (#E:ℚ):=by simp
  nlinarith
def z9 (p q:ℕ):ℚ:=(Nat.choose (p+q) p:ℚ) / (2:ℚ)^(p+q)
lemma za {α:Type*} (r:SRow α) :
 z6 r=z9 #r.1 #r.2*z7 r:=by
 simp only[z6,z9,z7]
 have hc:(0:ℚ)<(Nat.choose (#r.1+#r.2) #r.1:ℚ):=by
  exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
 field_simp[hc.ne']
lemma binomRatio_pos (p q:ℕ):0< z9 p q:=by
 simp only[z9]
 exact div_pos (by exact_mod_cast Nat.choose_pos (Nat.le_add_right p q)) (by positivity)
lemma zb (p q:ℕ):z9 p q=z9 q p:=by
 simp only[z9,add_comm p q,Nat.choose_symm_add]
lemma zc (p q:ℕ) :
 z9 (p+1) (q+1)=(z9 p (q+1)+z9 (p+1) q) / 2:=by
 simp only[z9]
 have h1:p+1+(q+1)=(p+q+1)+1:=by ring
 have h2:p+(q+1)=p+q+1:=by ring
 have h3:p+1+q=p+q+1:=by ring
 rw[h1,h2,h3,Nat.choose_succ_succ,pow_succ];push_cast;ring
lemma binomRatio_le_one (p q:ℕ):z9 p q≤1:=by
 simp only[z9]
 rw[div_le_one (by positivity)]
 have h:Nat.choose (p+q) p≤2^(p+q):=by
  have:=Nat.sum_range_choose (p+q)
  calc Nat.choose (p+q) p
      ≤ ∑ k∈Finset.range (p+q+1),Nat.choose (p+q) k:=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    _ = 2^(p+q):=this
 exact_mod_cast h
lemma zd {p q:ℕ} (hp:1≤ p) (hq:1≤ q) :
 z9 p q≤1 / 2:=by
 have a:∀ s p q:ℕ,p+q=s→1≤ p→1≤ q→ z9 p q≤1 / 2:=by
  intro s;induction s with
  | zero=>intro p q h;omega
  | succ s ih=>
   intro p q hs hp hq;by_cases c:p=1∨q=1
   · have b:∀ n:ℕ,2≤ n→ z9 1 (n - 1)≤1 / 2:=by
      intro n hn;simp only[z9]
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
     · rw[zb];have:=b (1+p) (by omega);simpa using this
   · have hp2:2≤ p:=by omega
     have hq2:2≤ q:=by omega
     have hr:=zc (p - 1) (q - 1)
     have h1:p - 1+1=p:=by omega
     have h2:q - 1+1=q:=by omega
     rw[h1,h2] at hr
     have ha:=ih (p - 1) q (by omega) (by omega) hq
     have hb:=ih p (q - 1) (by omega) hp (by omega)
     linarith
 exact a (p+q) p q rfl hp hq
lemma binomRatio_le_three_eighths {p q:ℕ} (hp:1≤ p) (hq:1≤ q) (hsum:3≤ p+q) :
 z9 p q≤3 / 8:=by
 have a:∀ k:ℕ,2≤ k→ z9 1 k≤3 / 8:=by
  intro k hk;induction k with
  | zero=>omega
  | succ k ih=>
   by_cases e:k=1
   · subst e;norm_num [z9]
   · simp only[z9]
     have b:(k+1:ℚ) / 2^(k+1)≤3 / 8:=by
      simpa[z9,show 1+k=k+1 by omega] using ih (by omega)
     have c:1+(k+1)=k+2:=by omega
     rw[c,Nat.choose_one_right,pow_succ]
     have:(k+2:ℚ)≤2*(k+1:ℚ):=by linarith
     calc ((k+2:ℕ):ℚ) / (2^(k+1)*2)
         ≤(2*(k+1:ℚ)) / (2^(k+1)*2):=by
           push_cast;exact div_le_div_of_nonneg_right this (by positivity)
       _ = (k+1:ℚ) / 2^(k+1):=by field_simp
       _≤3 / 8:=b
 have d:∀ s p q:ℕ,p+q=s→1≤ p→1≤ q→3≤ p+q→ z9 p q≤3 / 8:=by
  intro s;induction s with
  | zero=>intro p q h;omega
  | succ s ih=>
   intro p q hs hp hq hsum;by_cases f:p=1
   · subst f;exact a q (by omega)
   · by_cases g:q=1
     · subst g;rw[zb];exact a p (by omega)
     · have hr:=zc (p - 1) (q - 1)
       rw[show p - 1+1=p by omega,show q - 1+1=q by omega] at hr
       have ha:=ih (p - 1) q (by omega) (by omega) hq (by omega)
       have hb:=ih p (q - 1) (by omega) hp (by omega) (by omega)
       linarith
 exact d (p+q) p q rfl hp hq hsum
lemma binomRatio_le_five_sixteenths {p q:ℕ} (hp:2≤ p) (hq:2≤ q) (hsum:5≤ p+q) :
 z9 p q≤5 / 16:=by
 have a:∀ k:ℕ,3≤ k→ z9 2 k≤5 / 16:=by
  intro k hk;induction k with
  | zero=>omega
  | succ k ih=>
   by_cases e:k=2
   · subst e;norm_num [z9,show Nat.choose 5 2=10 by decide]
   · simp only[z9]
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
 have d:∀ s p q:ℕ,p+q=s→2≤ p→2≤ q→5≤ p+q→ z9 p q≤5 / 16:=by
  intro s;induction s with
  | zero=>intro p q h;omega
  | succ s ih=>
   intro p q hs hp hq hsum;by_cases f:p=2
   · subst f;exact a q (by omega)
   · by_cases g:q=2
     · subst g;rw[zb];exact a p (by omega)
     · have hr:=zc (p - 1) (q - 1)
       rw[show p - 1+1=p by omega,show q - 1+1=q by omega] at hr
       have ha:=ih (p - 1) q (by omega) (by omega) hq (by omega)
       have hb:=ih p (q - 1) (by omega) hp (by omega) (by omega)
       linarith
 exact d (p+q) p q rfl hp hq hsum
lemma binomRatio_le_63_256_bal {p:ℕ} (hp:5≤ p):z9 p p≤63 / 256:=by
 induction p with
 | zero=>omega
 | succ p ih=>
  by_cases e:p=4
  · subst e;norm_num [z9,show Nat.choose 10 5=252 by decide]
  · have hprev:=ih (by omega)
    have hr:z9 (p+1) (p+1)≤ z9 p p:=by
     simp only[z9]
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
lemma binomRatio_le_35_128_gain1 {q:ℕ} (hq:3≤ q):z9 (q+1) q≤35 / 128:=by
 induction q with
 | zero=>omega
 | succ q ih=>
  by_cases f:q=2
  · subst f;norm_num [z9,show Nat.choose 7 4=35 by decide]
  · have a:=ih (by omega)
    have hr:z9 (q+2) (q+1)≤ z9 (q+1) q:=by
     simp only[z9]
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
lemma binomRatio_le_quarter_gain2 {q:ℕ} (hq:1≤ q):z9 (q+2) q≤1 / 4:=by
 induction q with
 | zero=>omega
 | succ q ih=>
  by_cases d:q=0
  · subst d;norm_num [z9]
  · have a:=ih (by omega)
    have hr:z9 (q+3) (q+1)≤ z9 (q+2) q:=by
     simp only[z9];have ha:(2*q+3)*Nat.choose (2*q+2) (q+2)=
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
 (hcr:z5 R) {c:ℚ} (hc:0≤ c)
 (hrat:∀ r∈R,z9 #r.1 #r.2≤ c) :
 ∑ r∈R,z6 r≤ c:=by
 calc ∑ r∈R,z6 r
     = ∑ r∈R,z9 #r.1 #r.2*z7 r:=sum_congr rfl fun r _ => za r
   _≤ ∑ r∈R,c*z7 r:=sum_le_sum fun r hr=>
       mul_le_mul_of_nonneg_right (hrat r hr) (by simp only[z7];positivity)
   _ = c* ∑ r∈R,z7 r:=(mul_sum _ _ _).symm
   _≤ c*1:=mul_le_mul_of_nonneg_left (z8 #E E le_rfl R hsub hcr) hc
   _ = c:=mul_one c
lemma zf {α:Type*} [DecidableEq α] {E S:Finset α} {R:Finset (SRow α)}
 (hsub:∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcr:z5 R) (hno:∀ r∈R,Disjoint r.2 S) :
 Set.InjOn (fun r:SRow α=>(r.1\S,r.2)) R∧
 (∀ s∈R.image (fun r=>(r.1\S,r.2)),s.1⊆E\S∧s.2⊆E\S∧Disjoint s.1 s.2)∧
 z5 (R.image (fun r=>(r.1\S,r.2))):=by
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
 (hcr:z5 R) :
 (∀ s∈R.image Prod.swap,s.1⊆E∧s.2⊆E∧Disjoint s.1 s.2)∧
 z5 (R.image Prod.swap)∧
 ∑ s∈R.image Prod.swap,z6 s= ∑ r∈R,z6 r:=by
 refine ⟨?_,?_,?_⟩
 · intro s hs;rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact ⟨(hsub r hr).2.1,(hsub r hr).1,(hsub r hr).2.2.symm⟩
 · intro s hs s' hs' hne
   rcases mem_image.mp hs with ⟨r,hr,rfl⟩;rcases mem_image.mp hs' with ⟨r',hr',rfl⟩
   have ⟨h1,h2⟩:=hcr r hr r' hr' (fun h=>hne (by subst h;rfl))
   exact ⟨by simpa[inter_comm] using h2,by simpa[inter_comm] using h1⟩
 · rw[sum_image (fun x _ y _ h=>Prod.swap_injective h)];refine sum_congr rfl fun r _ => ?_;simp[z6,add_comm]
lemma strip_neg_cross {α:Type*} [DecidableEq α] {E S:Finset α} {R:Finset (SRow α)}
 (hsub:∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcr:z5 R) (hno:∀ r∈R,Disjoint r.1 S) :
 Set.InjOn (fun r:SRow α=>(r.1,r.2\S)) R∧
 (∀ s∈R.image (fun r=>(r.1,r.2\S)),s.1⊆E\S∧s.2⊆E\S∧Disjoint s.1 s.2)∧
 z5 (R.image (fun r=>(r.1,r.2\S))):=by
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
 z5 R:=by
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
def z14 (n:ℕ):ℕ:=
 match n % 8 with
 | 0=>0 | 1=>1 | 2=>1 | 3=>2
 | 4=>1 | 5=>2 | 6=>2 | _ => 3
def payB (v t:ℤ):Bool:=
 if decide (v< t) || decide (t<0) then false
 else
  let vn:ℕ:=v.toNat
  Nat.ble (vn / 8+z14 vn) t.toNat
def z15 (v t:ℤ):Bool:=
 match v,t with
 | .ofNat vn,.ofNat tn=>Nat.ble tn vn && Nat.ble (vn / 8+z14 vn) tn
 | _,_ => false
def z16 (a b:ℤ×ℤ):Bool:=
 z15 (15+a.1+a.2 - b.1 - b.2) (4+a.2 - b.2)
def p1B (r:ℤ×ℤ):Bool:=
 (match r.1 with | .ofNat m=>Nat.ble 12 m | _ => false) &&
 (match r.1 - 7*r.2 with | .ofNat k=>Nat.blt 0 k | _ => false) &&
 !z16 r (0,0) && !z16 (0,0) r
def z17:List ((ℤ×ℤ)×ℕ):=
 [((12,-1),12),((12,0),30),((13,-1),6),((14,0),12),((15,0),6),((15,1),24)]
def z18 (r:ℤ×ℤ):ℕ:=
 match r with
 | (12,-1)=>12 | (12,0)=>30 | (13,-1)=>6
 | (14,0)=>12 | (15,0)=>6 | (15,1)=>24
 | _ => 0
def z19:List (ℤ×ℤ):=[(26,2),(29,3)]
def z1a {α:Type*}:ℕ→ List α→ List (List α)
 | 0,_ => [[]]
 | _+1,[]=>[]
 | k+1,x :: xs=>
  (z1a k (x :: xs)).map (x :: ·)++z1a (k+1) xs
def z1b (a b:ℤ):Bool:=
 match b - a with | .ofNat _ => true | _ => false
def z1c (a b:ℤ):Bool:=
 match a - b with | .ofNat 0=>true | _ => false
def z1d (a b:ℤ×ℤ):Bool:=!(z1c a.1 b.1 && z1c a.2 b.2)
def z1e (r:ℤ×ℤ) (ms:List (ℤ×ℤ)):ℕ:=
 let n:=ms.length
 let idxs:=List.range n
 let baseLbs:List ℕ:=idxs.map fun i=>
  let a:=ms.getD i (0,0)
  let cnt:=idxs.foldl (fun acc j=>
   if j != i && z16 a (ms.getD j (0,0)) then acc+1 else acc) 0
  let need:ℤ:=(cnt:ℤ) - a.2
  if need<1 then 1 else need.toNat
 let lbs:List ℕ:=idxs.map fun i=>
  let a:=ms.getD i (0,0)
  let hit:=idxs.any fun j=>
   let b:=ms.getD j (0,0)
   let ab:=(a.1+b.1,a.2+b.2)
   j != i && z16 a b && z16 b a && z16 r ab && z1d r ab
  let b0:=baseLbs.getD i 1
  if hit && b0<2 then 2 else b0
 let term:=fun (a:ℤ×ℤ) (d:ℕ)=>z18 a / d
 let sumBase:=(idxs.map fun i=>term (ms.getD i (0,0)) (lbs.getD i 1)).foldl (·+·) 0
 let r0s:=idxs.filter fun i=>ms.getD i (0,0)== (12,0)
 let v1:=if r0s.length >= 2 && lbs.getD (r0s.getD 0 0) 1== 1 && lbs.getD (r0s.getD 1 0) 1== 1
  then sumBase - 15 else sumBase
 let v2:=if r0s.length >= 3 && z16 r (24,0) && z1d r (24,0) &&
  lbs.getD (r0s.getD 0 0) 1 <= 2 && lbs.getD (r0s.getD 1 0) 1 <= 2 &&
  lbs.getD (r0s.getD 2 0) 1 <= 2
  then Nat.min v1 (sumBase - 5) else v1
 let h0s:=idxs.filter fun i=>ms.getD i (0,0)== (15,1)
 let v3:=if h0s.length >= 3 && lbs.getD (h0s.getD 0 0) 1== 1 &&
  lbs.getD (h0s.getD 1 0) 1== 1 && lbs.getD (h0s.getD 2 0) 1== 1
  then Nat.min v2 (sumBase - 12) else v2
 if z19.contains r && z1b (r.2+1) (n:ℤ) then v3 - 6 else v3
def z1f (r:ℤ×ℤ):Bool:=
 let c:ℤ:=r.1 - 16 - 2*r.2
 if c >= 16 then true
 else
  let noSec:=z19.all (fun s=>z16 s r)
  if !noSec then false
  else if c >= 11 then true
  else
   let cw:ℤ:=6*c+(z18 r:ℤ)
   if cw<0 then false
   else
    let allowed:=(z17.map Prod.fst).filter (fun a=>!z16 a r)
    if allowed.isEmpty then true
    else
     let best5:ℕ:=
      (if allowed== [(13,-1)] then 6 else 40) -
      (if z19.contains r then 6 else 0)
     let ok5:=z1b (best5:ℤ) cw
     let ok14:=[1,2,3,4].all fun k=>
      (z1a k allowed).all fun ms=>
       z1b (z1e r ms:ℤ) cw
     ok5 && ok14
def z20 (lo cnt:ℕ):Bool:=
 (List.range cnt).all fun mi=>
  let m:ℤ:=(lo+mi:ℤ)
  (List.range 17).all fun di=>
   let d:ℤ:=(di:ℤ) - 10
   if p1B (m,d) then z1f (m,d) else true
theorem z21:z20 12 10=true:=by cbv
theorem z22:z20 22 1=true:=by cbv
theorem z23:z20 23 1=true:=by cbv
theorem z24:z20 24 1=true:=by cbv
theorem z25:z20 25 1=true:=by cbv
theorem z26:z20 26 1=true:=by cbv
set_option maxHeartbeats 800000 in
theorem z27:z20 27 1=true:=by cbv
def z28 (m:ℤ) (dLo dCnt:ℕ):Bool:=
 (List.range dCnt).all fun di=>
  let d:ℤ:=(dLo+di:ℤ) - 10
  if p1B (m,d) then z1f (m,d) else true
set_option maxHeartbeats 800000 in
theorem z29:z28 28 0 12=true:=by cbv
set_option maxHeartbeats 800000 in
theorem z2a:z28 28 12 5=true:=by cbv
set_option maxHeartbeats 800000 in
theorem z2b:z28 29 0 13=true:=by cbv
set_option maxHeartbeats 800000 in
theorem z2c:z28 29 13 4=true:=by cbv
set_option maxHeartbeats 800000 in
theorem z2d:z20 30 1=true:=by cbv
theorem z2e:z20 31 3=true:=by cbv
theorem z2f:z20 34 5=true:=by cbv
theorem z30:z20 39 6=true:=by cbv
lemma z31 {v t:ℕ} (h:payB v t=true) :
 ∃ c1 c2 c4 c8:ℕ,c1+c2+c4+c8=t∧c1+2*c2+4*c4+8*c8=v:=by
 simp only[payB,Bool.or_eq_true,decide_eq_true_eq] at h;split_ifs at h with hbad
 · push Not at hbad
   have hvt:t≤ v:=by omega
   have hmin:v / 8+z14 v≤ t:=by
    simpa using h
   have a:∃ c1 c2 c4:ℕ,c1+c2+c4=z14 v∧c1+2*c2+4*c4=v % 8:=by
    have hr:v % 8<8:=Nat.mod_lt v (by norm_num)
    unfold z14
    match hrem:v % 8 with
    | 0=>exact ⟨0,0,0,rfl,rfl⟩
    | 1=>exact ⟨1,0,0,rfl,rfl⟩
    | 2=>exact ⟨0,1,0,rfl,rfl⟩
    | 3=>exact ⟨1,1,0,rfl,rfl⟩
    | 4=>exact ⟨0,0,1,rfl,rfl⟩
    | 5=>exact ⟨1,0,1,rfl,rfl⟩
    | 6=>exact ⟨0,1,1,rfl,rfl⟩
    | 7=>exact ⟨1,1,1,rfl,rfl⟩
    | n+8=>omega
   rcases a with ⟨c1,c2,c4,hsum_w,hval_w⟩;have b:∀ (steps a1 a2 a4 a8:ℕ),
    steps+(a1+a2+a4+a8)≤ a1+2*a2+4*a4+8*a8→
    ∃ b1 b2 b4 b8:ℕ,
     b1+b2+b4+b8=a1+a2+a4+a8+steps∧
     b1+2*b2+4*b4+8*b8=a1+2*a2+4*a4+8*a8:=by
    intro steps;induction steps with
    | zero=>intro a1 a2 a4 a8 _;exact ⟨a1,a2,a4,a8,rfl,rfl⟩
    | succ s ih=>
     intro a1 a2 a4 a8 hle;by_cases h8:1≤ a8
     · rcases ih a1 a2 (a4+2) (a8 - 1) (by omega) with ⟨b1,b2,b4,b8,h1,h2⟩
       exact ⟨b1,b2,b4,b8,by omega,by omega⟩
     · by_cases h4:1≤ a4
       · rcases ih a1 (a2+2) (a4 - 1) a8 (by omega) with ⟨b1,b2,b4,b8,h1,h2⟩
         exact ⟨b1,b2,b4,b8,by omega,by omega⟩
       · by_cases h2:1≤ a2
         · rcases ih (a1+2) (a2 - 1) a4 a8 (by omega) with ⟨b1,b2,b4,b8,h1,h2⟩
           exact ⟨b1,b2,b4,b8,by omega,by omega⟩
         · omega
   rcases b (t - (v / 8+z14 v)) c1 c2 c4 (v / 8) (by omega) with ⟨b1,b2,b4,b8,hb1,hb2⟩
   exact ⟨b1,b2,b4,b8,by omega,by omega⟩
lemma z32 (v t:ℤ):z15 v t=payB v t:=by
 unfold z15 payB;cases v with
 | negSucc _ =>
  cases t with
  | negSucc _ => simp
  | ofNat tn=>
   rw[if_pos (by simp only[Bool.or_eq_true,decide_eq_true_eq];left;change Int.negSucc _<(tn:ℤ);omega)]
 | ofNat vn=>
  cases t with
  | negSucc _ =>
   rw[if_pos (by simp only[Bool.or_eq_true,decide_eq_true_eq];right;omega)]
  | ofNat tn=>
   simp only[Int.ofNat_eq_natCast,Nat.cast_lt,decide_eq_true_eq,Bool.or_eq_true,Int.toNat_natCast];by_cases b:vn< tn
   · simp[b,Nat.ble_eq,show ¬ tn≤ vn by omega]
   · have a:tn≤ vn:=by omega
     simp[b,show ¬ ((tn:ℤ)<0) by omega,Nat.ble_eq,a]
lemma z33 {m d:ℤ} (hp1:p1B (m,d)=true) (hc:m - 16 - 2*d<16) :
 z1f (m,d)=true:=by
 have hm12:12≤ m:=by
  simp only[p1B,Bool.and_eq_true] at hp1;have h1:=hp1.1.1.1;cases m with
  | negSucc _ => simp at h1
  | ofNat mn=>simp only[Nat.ble_eq] at h1;change (mn:ℤ)≥12;omega
 have h7d:7*d< m:=by
  simp only[p1B,Bool.and_eq_true] at hp1;have h2:=hp1.1.1.2;cases hsub:m - 7*d with
  | negSucc _ => rw[hsub] at h2;simp at h2
  | ofNat k=>rw[hsub] at h2;simp only[Nat.blt_eq] at h2;have hk:(k:ℤ)=m - 7*d:=hsub.symm;omega
 have hd_lo:-10≤ d:=by omega
 have hd_hi:d≤6:=by omega
 have hm_hi:m<45:=by omega
 let mn:ℕ:=m.toNat
 let di:ℕ:=(d+10).toNat
 have hm_eq:(mn:ℤ)=m:=by omega
 have a:(di:ℤ) - 10=d:=by omega
 have b:di<17:=by omega
 have c:∀ {lo cnt:ℕ},z20 lo cnt=true→ lo≤ mn→ mn< lo+cnt→
  z1f (m,d)=true:=fun {lo cnt} hk h1 h2=>by
  unfold z20 at hk
  have e:=List.all_eq_true.mp hk (mn - lo) (List.mem_range.mpr (by omega))
  have f:=List.all_eq_true.mp e di (List.mem_range.mpr b);dsimp only at f
  rw[show (lo:ℤ)+((mn - lo:ℕ):ℤ)=m by omega,a] at f;simpa[hp1] using f
 have g:∀ {mt:ℤ} {dLo dCnt:ℕ},z28 mt dLo dCnt=true→
  m=mt→ dLo≤ di→ di< dLo+dCnt→ z1f (m,d)=true:=fun {mt dLo dCnt} hk hme h1 h2=>by
  unfold z28 at hk
  have f:=List.all_eq_true.mp hk (di - dLo) (List.mem_range.mpr (by omega))
  dsimp only at f
  rw[show (dLo:ℤ)+((di - dLo:ℕ):ℤ) - 10=d by omega,← hme] at f;simpa[hp1] using f
 by_cases h:mn<22;· exact c z21 (by omega) h
 by_cases j:mn<23;· exact c z22 (by omega) j
 by_cases l:mn<24;· exact c z23 (by omega) l
 by_cases n:mn<25;· exact c z24 (by omega) n
 by_cases o:mn<26;· exact c z25 (by omega) o
 by_cases p:mn<27;· exact c z26 (by omega) p
 by_cases q:mn<28;· exact c z27 (by omega) q
 by_cases h29:mn<29
 · by_cases r:di<12
   · exact g z29 (by omega) (by omega) r
   · exact g z2a (by omega) (by omega) b
 by_cases h30:mn<30
 · by_cases s:di<13
   · exact g z2b (by omega) (by omega) s
   · exact g z2c (by omega) (by omega) b
 by_cases t:mn<31;· exact c z2d (by omega) t
 by_cases u:mn<34;· exact c z2e (by omega) u
 by_cases v:mn<39;· exact c z2f (by omega) v
 exact c z30 (by omega) (by omega)
lemma z34 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 {g:ZMod M} (hg1:g∈A) (hg2:2*g∈A) (hg4:4*g∈A) (hg8:8*g∈A)
 (hdist:g≠2*g∧g≠4*g∧g≠8*g∧2*g≠4*g∧2*g≠8*g∧4*g≠8*g)
 {S:Finset (ZMod M)} (hS:S⊆A\({g,2*g,4*g,8*g}:Finset (ZMod M)))
 (mult:ZMod M→ℕ) (j:ℤ)
 (hmark:(∑ x∈S,x - (#S:ZMod M)*g) -
  (∑ x∈A\({g,2*g,4*g,8*g}:Finset (ZMod M)),(mult x:ZMod M)*(x - g))=
  (j:ZMod M)*g)
 (hpay:z15 (15+j+((#S:ℤ) - ∑ x∈A\({g,2*g,4*g,8*g}:Finset (ZMod M)),(mult x:ℤ)))
  (4+((#S:ℤ) - ∑ x∈A\({g,2*g,4*g,8*g}:Finset (ZMod M)),(mult x:ℤ)))=true) :
 (∀ x∈A\({g,2*g,4*g,8*g}:Finset (ZMod M)),mult x=if x∈S then 1 else 0)∧
 (j:ZMod M)*g=0:=by
 classical
 set C:Finset (ZMod M):={g,2*g,4*g,8*g}
 set E:Finset (ZMod M):=A\C
 set e:ℤ:=(#S:ℤ) - ∑ x∈E,(mult x:ℤ)
 rw[z32] at hpay
 have hv_nn:0≤15+j+e:=by
  unfold payB at hpay;by_cases hf:(decide (15+j+e<4+e) || decide (4+e<0))=true
  · rw[if_pos hf] at hpay;cases hpay
  · simp only[Bool.or_eq_true,decide_eq_true_eq,not_or,not_lt] at hf;omega
 have ht_nn:0≤4+e:=by
  unfold payB at hpay;by_cases hf:(decide (15+j+e<4+e) || decide (4+e<0))=true
  · rw[if_pos hf] at hpay;cases hpay
  · simp only[Bool.or_eq_true,decide_eq_true_eq,not_or,not_lt] at hf;omega
 have a:payB (15+j+e).toNat (4+e).toNat=true:=by
  simpa[show ((15+j+e).toNat:ℤ)=15+j+e by omega,
   show ((4+e).toNat:ℤ)=4+e by omega] using hpay
 rcases z31 a with ⟨c1,c2,c4,c8,hct,hcv⟩
 have b:C⊆A:=by
  intro x hx;simp only[C,mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl | rfl | rfl <;> assumption
 have c:#C=4:=by
  simp only[C]
  rw[card_insert_of_notMem (by simp[hdist.1,hdist.2.1,hdist.2.2.1]),
   card_insert_of_notMem (by simp[hdist.2.2.2.1,hdist.2.2.2.2.1]),
   card_insert_of_notMem (by simp[hdist.2.2.2.2.2]),card_singleton]
 have d: ∑ x∈C,x=15*g:=by
  simp only[C]
  rw[sum_insert (by simp[hdist.1,hdist.2.1,hdist.2.2.1]),
   sum_insert (by simp[hdist.2.2.2.1,hdist.2.2.2.2.1]),
   sum_insert (by simp[hdist.2.2.2.2.2]),sum_singleton];ring
 have k:Disjoint C E:=Finset.disjoint_sdiff;have l:Disjoint C S:=k.mono_right hS
 let m:ZMod M→ℕ:=fun x=>
  (if x=g then c1 else 0)+(if x=2*g then c2 else 0)+
  (if x=4*g then c4 else 0)+(if x=8*g then c8 else 0)+
  (if x∈E then mult x else 0)
 have n:∀ f:ZMod M→ℕ,∑ x∈A,f x= ∑ x∈C,f x+ ∑ x∈E,f x:=fun f=>by
  rw[← sum_union k,Finset.union_sdiff_of_subset b]
 have o:∀ f:ZMod M→ ZMod M,∑ x∈A,f x= ∑ x∈C,f x+ ∑ x∈E,f x:=fun f=>by
  rw[← sum_union k,Finset.union_sdiff_of_subset b]
 have p: ∑ x∈A,m x=#(C∪S):=by
  rw[card_union_of_disjoint l,c,n]
  have q: ∑ x∈C,m x=c1+c2+c4+c8:=by
   have r:∀ x∈C,m x=
    (if x=g then c1 else 0)+(if x=2*g then c2 else 0)+
    (if x=4*g then c4 else 0)+(if x=8*g then c8 else 0):=fun x hx=>by
    simp[m,show x∉E from fun he=>(mem_sdiff.mp he).2 hx]
   rw[sum_congr rfl r];simp only[sum_add_distrib,Finset.sum_ite_eq',
    show g∈C by simp[C],show 2*g∈C by simp[C],
    show 4*g∈C by simp[C],show 8*g∈C by simp[C],ite_true]
  have s: ∑ x∈E,m x= ∑ x∈E,mult x:=
   sum_congr rfl fun x hx=>by
    have t:x∉C:=(mem_sdiff.mp hx).2
    simp[m,hx,show x≠ g from fun h=>t (by simp[C,h]),
     show x≠2*g from fun h=>t (by simp[C,h]),
     show x≠4*g from fun h=>t (by simp[C,h]),
     show x≠8*g from fun h=>t (by simp[C,h])]
  rw[q,s,hct]
  have:((4+e).toNat:ℤ)+ ∑ x∈E,(mult x:ℤ)=4+(#S:ℤ):=by omega
  exact_mod_cast this
 have u: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈C∪S,x:=by
  rw[sum_union l,d,o]
  have q: ∑ x∈C,(m x:ZMod M)*x=(c1+2*c2+4*c4+8*c8:ℕ)*g:=by
   have r:∀ x∈C,(m x:ZMod M)*x=
    (if x=g then (c1:ZMod M)*x else 0)+(if x=2*g then (c2:ZMod M)*x else 0)+
    (if x=4*g then (c4:ZMod M)*x else 0)+(if x=8*g then (c8:ZMod M)*x else 0):=
    fun x hx=>by
     have:x∉E:=fun he=>(mem_sdiff.mp he).2 hx
     simp only[m,this,ite_false,add_zero];split_ifs <;> push_cast <;> ring
   rw[sum_congr rfl r];simp only[sum_add_distrib,Finset.sum_ite_eq',
    show g∈C by simp[C],show 2*g∈C by simp[C],
    show 4*g∈C by simp[C],show 8*g∈C by simp[C],ite_true]
   push_cast;ring
  have s: ∑ x∈E,(m x:ZMod M)*x= ∑ x∈E,(mult x:ZMod M)*x:=
   sum_congr rfl fun x hx=>by
    have t:x∉C:=(mem_sdiff.mp hx).2
    simp[m,hx,show x≠ g from fun h=>t (by simp[C,h]),
     show x≠2*g from fun h=>t (by simp[C,h]),
     show x≠4*g from fun h=>t (by simp[C,h]),
     show x≠8*g from fun h=>t (by simp[C,h])]
  have v: ∑ x∈E,(mult x:ZMod M)*(x - g)=
   ∑ x∈E,(mult x:ZMod M)*x - (∑ x∈E,(mult x:ZMod M))*g:=by
   simp_rw[mul_sub,sum_sub_distrib,← sum_mul]
  have w:((c1+2*c2+4*c4+8*c8:ℕ):ZMod M)=(15:ZMod M)+(j:ZMod M)+(e:ZMod M):=by
   rw[hcv];rw[show (15:ZMod M)+(j:ZMod M)+(e:ZMod M)=((15+j+e:ℤ):ZMod M) by push_cast;rfl]
   have:((15+j+e).toNat:ℤ)=15+j+e:=by omega
   rw[← this];push_cast;rfl
  have y:(e:ZMod M)=(#S:ZMod M) - ∑ x∈E,(mult x:ZMod M):=by
   dsimp[e];push_cast;rfl
  rw[q,s,w,y];rw[v] at hmark;linear_combination -hmark
 have z:=z2 hA (union_subset b (hS.trans sdiff_subset)) m p u
 have ha:∀ x∈E,mult x=if x∈S then 1 else 0:=fun x hx=>by
  have t:x∉C:=(mem_sdiff.mp hx).2;have hmx:=z x (mem_sdiff.mp hx).1
  have hc:m x=mult x:=by
   simp[m,hx,show x≠ g from fun h=>t (by simp[C,h]),
    show x≠2*g from fun h=>t (by simp[C,h]),
    show x≠4*g from fun h=>t (by simp[C,h]),
    show x≠8*g from fun h=>t (by simp[C,h])]
  simpa[hc,t] using hmx
 refine ⟨ha,?_⟩
 have hd: ∑ x∈E,(mult x:ZMod M)*(x - g)= ∑ x∈S,x - (#S:ZMod M)*g:=by
  have: ∑ x∈E,(mult x:ZMod M)*(x - g)= ∑ x∈S,(x - g):=by
   have h1: ∑ x∈E,(mult x:ZMod M)*(x - g)= ∑ x∈E,if x∈S then (x - g) else 0:=
    sum_congr rfl fun x hx=>by rw[ha x hx];by_cases hg:x∈S <;> simp[hg]
   rw[h1,← sum_subset (f:=fun x=>if x∈S then (x - g) else 0) hS fun x _ hg=>if_neg hg];exact sum_congr rfl fun x hx=>if_pos hx
  rw[this,sum_sub_distrib,sum_const,nsmul_eq_mul]
 rw[hd,sub_self] at hmark;exact hmark.symm
lemma z35 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 {g:ZMod M} (hg1:g∈A) (hg2:2*g∈A) (hg4:4*g∈A) (hg8:8*g∈A)
 (hdist:g≠2*g∧g≠4*g∧g≠8*g∧2*g≠4*g∧2*g≠8*g∧4*g≠8*g)
 {S T:Finset (ZMod M)}
 (hS:S⊆A\({g,2*g,4*g,8*g}:Finset (ZMod M)))
 (hT:T⊆A\({g,2*g,4*g,8*g}:Finset (ZMod M)))
 (hb: ∑ x∈S,x - (#S:ZMod M)*g= ∑ x∈T,x - (#T:ZMod M)*g):S=T:=by
 classical
 set E:=A\({g,2*g,4*g,8*g}:Finset (ZMod M))
 have aux:∀ S T:Finset (ZMod M),S⊆E→ T⊆E→#T≤#S→
  ∑ x∈S,x - (#S:ZMod M)*g= ∑ x∈T,x - (#T:ZMod M)*g→ S=T:=by
  intro S T hS hT hle hb
  let mult:ZMod M→ℕ:=fun x=>if x∈T then 1 else 0
  have a: ∑ x∈E,(mult x:ZMod M)*(x - g)= ∑ x∈T,x - (#T:ZMod M)*g:=by
   have: ∑ x∈E,(mult x:ZMod M)*(x - g)= ∑ x∈T,(x - g):=by
    have h1: ∑ x∈E,(mult x:ZMod M)*(x - g)= ∑ x∈E,if x∈T then (x - g) else 0:=
     sum_congr rfl fun x _ => by dsimp[mult];by_cases d:x∈T <;> simp[d]
    rw[h1,← sum_subset (f:=fun x=>if x∈T then (x - g) else 0) hT fun x _ d=>if_neg d];exact sum_congr rfl fun x hx=>if_pos hx
   rw[this,sum_sub_distrib,sum_const,nsmul_eq_mul]
  have b: ∑ x∈E,(mult x:ℤ)=(#T:ℤ):=by
   have: ∑ x∈E,mult x=#T:=by
    dsimp[mult];rw[Finset.sum_ite,sum_const_zero,add_zero,sum_const,smul_eq_mul,mul_one];congr 1;ext x;simp only[mem_filter];exact ⟨fun h=>h.2,fun h=>⟨hT h,h⟩⟩
   exact_mod_cast this
  have c:z15 (15+0+((#S:ℤ) - ∑ x∈E,(mult x:ℤ)))
   (4+((#S:ℤ) - ∑ x∈E,(mult x:ℤ)))=true:=by
   rw[b]
   set e:ℕ:=#S - #T
   have he:(#S:ℤ) - (#T:ℤ)=(e:ℤ):=by omega
   rw[he,show (15:ℤ)+0+e=((15+e:ℕ):ℤ) by omega,
    show (4:ℤ)+e=((4+e:ℕ):ℤ) by omega]
   unfold z15;simp only[Nat.ble_eq,Bool.and_eq_true]
   refine ⟨by omega,?_⟩
   have:(15+e) / 8+z14 (15+e)≤4+e:=by
    have hrem:z14 (15+e)≤3:=by unfold z14;split <;> omega
    omega
   exact this
  have ⟨heq,_⟩:=z34 hA hg1 hg2 hg4 hg8 hdist hS mult 0
   (by rw[a,hb,sub_self];simp) c
  ext x;constructor
  · intro hx;have:=heq x (hS hx);simpa[mult,hx] using this
  · intro hx;have:=heq x (hT hx);by_contra hn;simp[mult,hx,hn] at this
 rcases le_total #T #S with h | h
 · exact aux S T hS hT h hb
 · exact (aux T S hT hS h hb.symm).symm
lemma z36 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 {g:ZMod M} (hg1:g∈A) (hg2:2*g∈A) (hg4:4*g∈A) (hg8:8*g∈A)
 (hdist:g≠2*g∧g≠4*g∧g≠8*g∧2*g≠4*g∧2*g≠8*g∧4*g≠8*g)
 {S T:Finset (ZMod M)}
 (hS:S⊆A\({g,2*g,4*g,8*g}:Finset (ZMod M)))
 (hT:T⊆A\({g,2*g,4*g,8*g}:Finset (ZMod M)))
 (hne:S≠ T) {m:ℕ} (hm_pos:0< m)
 (hstep: ∑ x∈T,x - (#T:ZMod M)*g=(∑ x∈S,x - (#S:ZMod M)*g)+(m:ZMod M)*g) :
 p1B ((m:ℤ),(#T:ℤ) - (#S:ℤ))=true:=by
 classical
 set E:=A\({g,2*g,4*g,8*g}:Finset (ZMod M))
 set d:ℤ:=(#T:ℤ) - (#S:ℤ)
 have a:∀ (X Y:Finset (ZMod M)),X⊆E→ Y⊆E→ X≠ Y→∀ j:ℤ,
  (∑ x∈X,x - (#X:ZMod M)*g) - (∑ x∈Y,x - (#Y:ZMod M)*g)=(j:ZMod M)*g→
  z15 (15+j+((#X:ℤ) - (#Y:ℤ))) (4+((#X:ℤ) - (#Y:ℤ)))=false:=by
  intro X Y hX hY hXY j hj;cases hb:z15 (15+j+((#X:ℤ) - (#Y:ℤ))) (4+((#X:ℤ) - (#Y:ℤ)))
  · rfl
  · exfalso
    let mult:ZMod M→ℕ:=fun x=>if x∈Y then 1 else 0
    have b: ∑ x∈E,(mult x:ZMod M)*(x - g)= ∑ x∈Y,x - (#Y:ZMod M)*g:=by
     have: ∑ x∈E,(mult x:ZMod M)*(x - g)= ∑ x∈Y,(x - g):=by
      have h1: ∑ x∈E,(mult x:ZMod M)*(x - g)= ∑ x∈E,if x∈Y then (x - g) else 0:=
       sum_congr rfl fun x _ => by dsimp[mult];by_cases y:x∈Y <;> simp[y]
      rw[h1,← sum_subset (f:=fun x=>if x∈Y then (x - g) else 0) hY fun x _ y=>if_neg y];exact sum_congr rfl fun x hx=>if_pos hx
     rw[this,sum_sub_distrib,sum_const,nsmul_eq_mul]
    have c: ∑ x∈E,(mult x:ℤ)=(#Y:ℤ):=by
     have: ∑ x∈E,mult x=#Y:=by
      dsimp[mult];rw[Finset.sum_ite,sum_const_zero,add_zero,sum_const,smul_eq_mul,mul_one];congr 1;ext x;simp only[mem_filter];exact ⟨fun h=>h.2,fun h=>⟨hY h,h⟩⟩
     exact_mod_cast this
    have ⟨heq,_⟩:=z34 hA hg1 hg2 hg4 hg8 hdist hX mult j
     (by rw[b];exact hj) (by rwa [c])
    apply hXY;ext x;constructor
    · intro hx;have:=heq x (hX hx);simpa[mult,hx] using this
    · intro hx;have:=heq x (hY hx);by_contra hn;simp[mult,hx,hn] at this
 have e:z16 ((m:ℤ),d) (0,0)=false:=by
  unfold z16;have h0:=a T S hT hS hne.symm (m:ℤ) (by rw[hstep];push_cast;ring)
  have k:15+(m:ℤ)+d - 0 - 0=15+(m:ℤ)+((#T:ℤ) - (#S:ℤ)):=by dsimp[d];ring
  have l:4+d - 0=4+((#T:ℤ) - (#S:ℤ)):=by dsimp[d];ring
  rw[k,l];exact h0
 have n:z16 (0,0) ((m:ℤ),d)=false:=by
  unfold z16;simpa[d,sub_eq_add_neg,add_assoc] using a S T hS hT hne (-(m:ℤ))
   (by push_cast;rw[hstep];ring)
 have o:12≤ m:=by
  by_contra hlt;push Not at hlt
  by_cases hd0:d≤0
  · have:z16 (0,0) ((m:ℤ),d)=true:=by
     unfold z16 z15
     set v:ℕ:=15 - m+(-d).toNat
     set t:ℕ:=4+(-d).toNat
     have hv:(15:ℤ)+0+0 - m - d=(v:ℤ):=by omega
     have ht:(4:ℤ)+0 - d=(t:ℤ):=by omega
     rw[hv,ht];simp only[Nat.ble_eq,Bool.and_eq_true]
     have p:z14 v≤3:=by unfold z14;split <;> omega
     have q:(15 - m) / 8+z14 (15 - m)≤4:=by
      interval_cases m <;> decide
     exact ⟨by omega,by omega⟩
    rw[n] at this;cases this
  · have:z16 ((m:ℤ),d) (0,0)=true:=by
     unfold z16 z15
     set v:ℕ:=15+m+(d.toNat)
     set t:ℕ:=4+d.toNat
     have hv:(15:ℤ)+m+d - 0 - 0=(v:ℤ):=by omega
     have ht:(4:ℤ)+d - 0=(t:ℤ):=by omega
     rw[hv,ht];simp only[Nat.ble_eq,Bool.and_eq_true]
     have q:(15+m) / 8+z14 (15+m)≤5:=by
      interval_cases m <;> decide
     have p:z14 v≤3:=by unfold z14;split <;> omega
     have r:v / 8+z14 v≤ t:=by
      by_cases hd1:d=1
      · have h16:(16+m) / 8+z14 (16+m)≤5:=by interval_cases m <;> decide
        have s:v=16+m:=by omega
        rw[s];omega
      · by_cases hd2:d=2
        · have:(17+m) / 8+z14 (17+m)≤6:=by interval_cases m <;> decide
          omega
        · have hd3:3≤ d:=by omega
          have u:v≤26+d.toNat:=by omega
          have hvq:v / 8≤(26+d.toNat) / 8:=Nat.div_le_div_right u;omega
     exact ⟨by omega,r⟩
    rw[e] at this;cases this
 have h7d:7*d<(m:ℤ):=by
  by_contra hge;push Not at hge
  have hd_pos:1≤ d:=by omega
  have:z16 ((m:ℤ),d) (0,0)=true:=by
   unfold z16 z15
   set v:ℕ:=(15+m+d).toNat
   set t:ℕ:=(4+d).toNat
   have hv:(15:ℤ)+m+d - 0 - 0=(v:ℤ):=by omega
   have ht:(4:ℤ)+d - 0=(t:ℤ):=by omega
   rw[hv,ht];simp only[Nat.ble_eq,Bool.and_eq_true]
   have p:z14 v≤3:=by unfold z14;split <;> omega
   have hq:v / 8≤ d.toNat+1:=by omega
   exact ⟨by omega,by omega⟩
  rw[e] at this;cases this
 simp only[p1B,Bool.and_eq_true,Bool.not_eq_true',e,n,and_true];refine ⟨?_,?_⟩
 · exact Nat.ble_eq.mpr o
 · have w:(m:ℤ) - 7*d=(((m:ℤ) - 7*d).toNat:ℤ):=by omega
   rw[w];change Nat.blt 0 ((m:ℤ) - 7*d).toNat=true
   exact Nat.blt_eq.mpr (by omega)
lemma z37 {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A) (hM:M<2^#A)
 {g:ZMod M} (hg1:g∈A) (hg2:2*g∈A) (hg4:4*g∈A) (hg8:8*g∈A)
 (hdist:g≠2*g∧g≠4*g∧g≠8*g∧2*g≠4*g∧2*g≠8*g∧4*g≠8*g)
 (ho:addOrderOf g=24)
 (hp1_pair:∀ S T:Finset (ZMod M),
  S⊆A\({g,2*g,4*g,8*g}:Finset (ZMod M))→
  T⊆A\({g,2*g,4*g,8*g}:Finset (ZMod M))→
  S≠ T→∀ m:ℕ,0< m→ m<24→
   ∑ x∈T,x - (#T:ZMod M)*g=(∑ x∈S,x - (#S:ZMod M)*g)+(m:ZMod M)*g→
   m=12∧#T=#S):False:=by
 classical
 set E:=A\({g,2*g,4*g,8*g}:Finset (ZMod M))
 have a:#({g,2*g,4*g,8*g}:Finset (ZMod M))=4:=by
  rw[card_insert_of_notMem (by simp[hdist.1,hdist.2.1,hdist.2.2.1]),
   card_insert_of_notMem (by simp[hdist.2.2.2.1,hdist.2.2.2.2.1]),
   card_insert_of_notMem (by simp[hdist.2.2.2.2.2]),card_singleton]
 have b:({g,2*g,4*g,8*g}:Finset (ZMod M))⊆A:=by
  intro x hx;simp only[mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl | rfl | rfl <;> assumption
 have c:#E=#A - 4:=by rw[Finset.card_sdiff_of_subset b,a]
 let mark:Finset (ZMod M)→ ZMod M:=fun S=> ∑ x∈S,x - (#S:ZMod M)*g
 let isPaired:Finset (ZMod M)→ Prop:=fun S=>∃ T∈E.powerset,T≠ S∧mark T=mark S+12*g
 let paired:=E.powerset.filter isPaired
 let pairOf:Finset (ZMod M)→ SRow (ZMod M):=fun S=>
  if h:isPaired S then (S\h.choose,h.choose\S) else (∅,∅)
 let R:=paired.image pairOf
 have d:z5 R:=by
  intro r1 hr1 r2 hr2 hne;rcases mem_image.mp hr1 with ⟨S1,hS1,rfl⟩;rcases mem_image.mp hr2 with ⟨S2,hS2,rfl⟩;have e:=(mem_filter.mp hS1).2;have j:=(mem_filter.mp hS2).2
  set T1:=e.choose
  set T2:=j.choose
  have l:T1⊆E:=mem_powerset.mp e.choose_spec.1;have n:T2⊆E:=mem_powerset.mp j.choose_spec.1;have o:S1⊆E:=mem_powerset.mp (mem_filter.mp hS1).1;have s:S2⊆E:=mem_powerset.mp (mem_filter.mp hS2).1
  have t:#T1=#S1:=by
   have u:mark T1=mark S1+((12:ℕ):ZMod M)*g:=by simpa[T1] using e.choose_spec.2.2
   exact (hp1_pair S1 T1 o l (Ne.symm e.choose_spec.2.1) 12 (by omega) (by omega) u).2
  have v:#T2=#S2:=by
   have w:mark T2=mark S2+((12:ℕ):ZMod M)*g:=by simpa[T2] using j.choose_spec.2.2
   exact (hp1_pair S2 T2 s n (Ne.symm j.choose_spec.2.1) 12 (by omega) (by omega) w).2
  have y:pairOf S1=(S1\T1,T1\S1):=dif_pos e;have z:pairOf S2=(S2\T2,T2\S2):=dif_pos j;rw[y,z] at hne ⊢;have ha:∀ (S T:Finset (ZMod M)),S⊆E→ T⊆E→#T=#S→
   mark T=mark S+12*g→
   #(S\T)=#(T\S)∧ ∑ x∈S\T,x - ∑ x∈T\S,x=-(12*g):=by
   intro S T _ _ hc hm;have h1:=Finset.card_sdiff_add_card_inter S T;have h2:=Finset.card_sdiff_add_card_inter T S;rw[inter_comm] at h2;have hb:=Finset.sum_sdiff (s₁:=S∩T) (s₂:=S) inter_subset_left (f:=fun x=>x);have hd:=Finset.sum_sdiff (s₁:=T∩S) (s₂:=T) inter_subset_left (f:=fun x=>x)
   have hf:S\(S∩T)=S\T:=by ext x;simp
   have hg:T\(T∩S)=T\S:=by ext x;simp
   rw[hf] at hb;rw[hg,inter_comm] at hd
   have hmk: ∑ x∈T,x - ∑ x∈S,x=12*g:=by
    dsimp[mark] at hm;rw[hc] at hm;linear_combination hm
   exact ⟨by omega,by linear_combination hb - hd - hmk⟩
  have ⟨hc1,hs1⟩:=ha S1 T1 o l t e.choose_spec.2.2;have ⟨hc2,hs2⟩:=ha S2 T2 s n v j.choose_spec.2.2
  have hi:(S1\T1).Nonempty∨(T1\S1).Nonempty:=Or.inl <| by
   by_contra he;rw[Finset.not_nonempty_iff_eq_empty] at he
   have hj:S1⊆T1:=sdiff_eq_empty_iff_subset.mp he;exact e.choose_spec.2.1 (eq_of_subset_of_card_le hj t.le).symm
  have hl:(S2\T2).Nonempty∨(T2\S2).Nonempty:=Or.inl <| by
   by_contra he;rw[Finset.not_nonempty_iff_eq_empty] at he
   have hn:S2⊆T2:=sdiff_eq_empty_iff_subset.mp he;exact j.choose_spec.2.1 (eq_of_subset_of_card_le hn v.le).symm
  have ht:z11 A E 0 (-(12*g)) {(S1\T1,T1\S1),(S2\T2,T2\S2)}:=by
   intro r hr;simp only[mem_insert,mem_singleton] at hr;rcases hr with rfl | rfl
   · exact ⟨sdiff_subset.trans o,sdiff_subset.trans l,
      disjoint_left.mpr fun x h1 h2=>(mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1,
      hi,by dsimp;omega,hs1⟩
   · exact ⟨sdiff_subset.trans s,sdiff_subset.trans n,
      disjoint_left.mpr fun x h1 h2=>(mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1,
      hl,by dsimp;omega,hs2⟩
  exact z12 sdiff_subset hA ht (r:=(S1\T1,T1\S1)) (r':=(S2\T2,T2\S2))
   (by simp) (by simp) hne
 have hv:∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2:=by
  intro r hr;rcases mem_image.mp hr with ⟨S,hS,rfl⟩;have hp:=(mem_filter.mp hS).2;dsimp[pairOf];rw[dif_pos hp];exact ⟨sdiff_subset.trans (mem_powerset.mp (mem_filter.mp hS).1),
   sdiff_subset.trans (mem_powerset.mp hp.choose_spec.1),
   disjoint_left.mpr fun x h1 h2=>(mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1⟩
 have hw: ∑ r∈R,z6 r≤(1:ℚ) / 2:=
  ze hv d (by norm_num) (fun r hr=>by
   rcases mem_image.mp hr with ⟨S,hS,rfl⟩;have hp:=(mem_filter.mp hS).2;dsimp[pairOf];rw[dif_pos hp];have hSE:=mem_powerset.mp (mem_filter.mp hS).1;have hTE:=mem_powerset.mp hp.choose_spec.1
   have haa:=(hp1_pair S hp.choose hSE hTE (Ne.symm hp.choose_spec.2.1) 12 (by omega) (by omega) (by simpa using hp.choose_spec.2.2)).2
   have h1:=Finset.card_sdiff_add_card_inter S hp.choose;have h2:=Finset.card_sdiff_add_card_inter hp.choose S;rw[inter_comm] at h2
   have hab:#(S\hp.choose)=#(hp.choose\S):=by omega
   have hac:1≤#(S\hp.choose):=by
    by_contra h0;push Not at h0
    have he1:S⊆hp.choose:=sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have he2:hp.choose⊆S:=sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    exact hp.choose_spec.2.1 (Finset.Subset.antisymm he2 he1)
   rw[hab]
   exact zd hac hac |> fun _ => by
    have haf:∀ p:ℕ,1≤ p→ z9 p p≤1 / 2:=by
     intro p hp';induction p,hp' using Nat.le_induction with
     | base=>norm_num [z9]
     | succ k hk ih=>
      have h1':z9 (k+1) (k+1)=z9 (k+1) k:=by
       have hpa:z9 (k+1) (k+1)=(z9 k (k+1)+z9 (k+1) k) / 2:=by
        have:=zc k k;simpa[Nat.add_comm] using this
       rw[hpa,zb k (k+1)];ring
      have h2':z9 (k+1) k≤ z9 k k:=by
       unfold z9
       have hch:Nat.choose (k+1+k) (k+1)≤2*Nat.choose (k+k) k:=by
        have h1:(k+k).succ.choose k.succ=(k+k).choose k+(k+k).choose (k+1):=
         Nat.choose_succ_succ (k+k) k
        have h2:Nat.choose (k+k) (k+1)≤ Nat.choose (k+k) k:=
         Nat.le_of_mul_le_mul_left (by
          have hs:=Nat.choose_succ_right_eq (k+k) k
          rw[show k+k - k=k by omega] at hs
          nlinarith) (by omega:0< k+1)
        have h3:(k+1+k).choose (k+1)=(k+k).succ.choose k.succ:=by
         rw[show k+1+k=(k+k).succ by omega]
        rw[h3,h1];omega
       have hchQ:(Nat.choose (k+1+k) (k+1):ℚ)≤2*(Nat.choose (k+k) k:ℚ):=by exact_mod_cast hch
       rw[show k+1+k=(k+k)+1 by omega,pow_succ]
       have hac:(0:ℚ)<(2:ℚ)^(k+k):=by positivity
       rw[div_le_div_iff₀ (by positivity) (by positivity)];have hmul:(Nat.choose (k+k+1) (k+1):ℚ)*(2:ℚ)^(k+k)≤
        (2*(Nat.choose (k+k) k:ℚ))*(2:ℚ)^(k+k):=mul_le_mul_of_nonneg_right (by simpa[show k+k+1=k+1+k by omega] using hchQ) hac.le
       linarith
      linarith
    exact haf _ (by omega))
 have haj:(#paired:ℚ)≤(1 / 2:ℚ)*(2:ℚ)^#E:=by
  have hak:#paired= ∑ r∈R,#(paired.filter (fun S=>pairOf S=r)):=by
   rw[← card_biUnion]
   · congr 1;ext S;simp only[R,mem_biUnion,mem_image,mem_filter];exact ⟨fun hS=>⟨pairOf S,⟨S,hS,rfl⟩,hS,rfl⟩,fun ⟨_,_,hS,_⟩=>hS⟩
   · intro r1 _ r2 _ hne;refine disjoint_left.mpr fun S h1 h2=>hne ?_;rw[← (mem_filter.mp h1).2,(mem_filter.mp h2).2]
  have hfib:∀ r∈R,(#(paired.filter (fun S=>pairOf S=r)):ℚ)≤ z6 r*(2:ℚ)^#E:=by
   intro r hr;rcases mem_image.mp hr with ⟨S0,hS0,rfl⟩
   have ham:Disjoint (pairOf S0).1 (pairOf S0).2:=by
    have hp:=(mem_filter.mp hS0).2;dsimp[pairOf];rw[dif_pos hp];exact disjoint_left.mpr fun x h1 h2=>(mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
   have han:(pairOf S0).1∪(pairOf S0).2⊆E:=by
    have hp:=(mem_filter.mp hS0).2;dsimp[pairOf];rw[dif_pos hp];exact union_subset (sdiff_subset.trans (mem_powerset.mp (mem_filter.mp hS0).1))
     (sdiff_subset.trans (mem_powerset.mp hp.choose_spec.1))
   have hao:paired.filter (fun S=>pairOf S=pairOf S0)⊆
    (E\((pairOf S0).1∪(pairOf S0).2)).powerset.image (fun U=>(pairOf S0).1∪U):=by
    intro S hS;have hSp:=(mem_filter.mp hS).1;have haq:=(mem_filter.mp hS).2;have hp:=(mem_filter.mp hSp).2;dsimp[pairOf] at haq;rw[dif_pos hp] at haq;have h1:(pairOf S0).1=S\hp.choose:=(Prod.mk.inj haq).1.symm;have h2:(pairOf S0).2=hp.choose\S:=(Prod.mk.inj haq).2.symm;refine mem_image.mpr ⟨S\(pairOf S0).1,mem_powerset.mpr ?_,
     Finset.union_sdiff_of_subset (h1 ▸ sdiff_subset)⟩
    intro x hx;rcases mem_sdiff.mp hx with ⟨hxS,hx1⟩;refine mem_sdiff.mpr ⟨mem_powerset.mp (mem_filter.mp hSp).1 hxS,?_⟩;intro hu;rcases mem_union.mp hu with h' | h'
    · exact hx1 h'
    · rw[h2] at h';exact (mem_sdiff.mp h').2 hxS
   have har:#(paired.filter (fun S=>pairOf S=pairOf S0))≤
    2^(#E - (#(pairOf S0).1+#(pairOf S0).2)):=
    (card_le_card hao).trans (Finset.card_image_le.trans (by
     rw[Finset.card_powerset,Finset.card_sdiff_of_subset han,card_union_of_disjoint ham]))
   have has:#(pairOf S0).1+#(pairOf S0).2≤#E:=by
    rw[← card_union_of_disjoint ham];exact card_le_card han
   calc (#(paired.filter (fun S=>pairOf S=pairOf S0)):ℚ)
       ≤(2:ℚ)^(#E - (#(pairOf S0).1+#(pairOf S0).2)):=by exact_mod_cast har
     _ = z6 (pairOf S0)*(2:ℚ)^#E:=by
       unfold z6;rw[one_div,inv_mul_eq_div,eq_div_iff (by positivity),← pow_add,
         Nat.sub_add_cancel has]
  calc (#paired:ℚ)= ∑ r∈R,(#(paired.filter (fun S=>pairOf S=r)):ℚ):=by
        exact_mod_cast hak
    _≤ ∑ r∈R,z6 r*(2:ℚ)^#E:=sum_le_sum hfib
    _ = (∑ r∈R,z6 r)*(2:ℚ)^#E:=by rw[← sum_mul]
    _≤(1 / 2:ℚ)*(2:ℚ)^#E:=mul_le_mul_of_nonneg_right hw (by positivity)
 let G:AddSubgroup (ZMod M):=AddSubgroup.zmultiples g
 have hat:Nat.card G=24:=by
  rw[show Nat.card G=addOrderOf g from Nat.card_zmultiples g,ho]
 let cosets:=E.powerset.image (fun S=>(QuotientAddGroup.mk (mark S):ZMod M ⧸ G))
 have hau:∀ q∈cosets,#(E.powerset.filter (fun S=>(QuotientAddGroup.mk (mark S):ZMod M ⧸ G)=q))≤2:=by
  intro q _
  by_contra hgt;push Not at hgt
  have hav:=hgt;rcases Finset.exists_subset_card_eq hav with ⟨W,hWsub,hWcard⟩;rcases Finset.card_eq_three.mp hWcard with ⟨S1,S2,S3,h12,h13,h23,hWeq⟩;have haw:∀ S∈({S1,S2,S3}:Finset (Finset (ZMod M))),
   S∈E.powerset∧(QuotientAddGroup.mk (mark S):ZMod M ⧸ G)=q:=fun S hS=>
   mem_filter.mp (hWsub (hWeq ▸ hS))
  have hax:∀ S T:Finset (ZMod M),S∈({S1,S2,S3}:Finset (Finset (ZMod M)))→
   T∈({S1,S2,S3}:Finset (Finset (ZMod M)))→ S≠ T→
   mark T=mark S+12*g:=fun S T hS hT hne=>by
   have hq:(QuotientAddGroup.mk (mark T - mark S):ZMod M ⧸ G)=0:=by
    rw[QuotientAddGroup.mk_sub,(haw T hT).2,(haw S hS).2,sub_self]
   rw[QuotientAddGroup.eq_zero_iff] at hq;rcases hq with ⟨k,hk⟩
   have hay:((k.emod 24).toNat:ZMod M)*g=(k:ℤ) • g:=by
    have haz:k=24*(k / 24)+k.emod 24:=(Int.mul_ediv_add_emod k 24).symm
    have h24:(24:ZMod M)*g=0:=by have h:=addOrderOf_nsmul_eq_zero g;rw[ho] at h;simpa[nsmul_eq_mul] using h
    have hnn:0≤ k.emod 24:=Int.emod_nonneg k (by omega)
    have hbc:((k.emod 24).toNat:ZMod M)=((k.emod 24:ℤ):ZMod M):=by
     have:=Int.toNat_of_nonneg hnn;exact_mod_cast congrArg (Int.cast:ℤ→ ZMod M) this
    rw[hbc,zsmul_eq_mul];conv_rhs=>rw[haz]
    push_cast
    have hbd:(24:ZMod M)*((k / 24:ℤ):ZMod M)*g=0:=by rw[mul_assoc,mul_comm ((k / 24:ℤ):ZMod M) g,← mul_assoc,h24,zero_mul]
    rw[add_mul,hbd,zero_add]
   set r:=(k.emod 24).toNat
   have hbe:r<24:=by
    have h1:=Int.emod_lt_of_pos k (by omega:(0:ℤ)<24)
    have h2:=Int.emod_nonneg k (by omega:(24:ℤ)≠0)
    have h3:(r:ℤ)=k.emod 24:=Int.toNat_of_nonneg h2
    have h4:(r:ℤ)<(24:ℤ):=by rw[h3];exact h1
    exact_mod_cast h4
   have hbf:0< r:=by
    by_contra h0;push Not at h0
    have hr0:r=0:=by omega
    have:mark T=mark S:=by
     have hbh:mark T - mark S=0:=by
      have hk':mark T - mark S=k • g:=hk.symm;rw[hk',← hay];change (r:ZMod M)*g=0;rw[hr0];simp
     linear_combination hbh
    exact hne (z35 hA hg1 hg2 hg4 hg8 hdist
     (mem_powerset.mp (haw T hT).1) (mem_powerset.mp (haw S hS).1) this).symm
   have hbj:mark T=mark S+(r:ZMod M)*g:=by
    have hbh:mark T - mark S=(r:ZMod M)*g:=by
     have hk':mark T - mark S=k • g:=hk.symm;rw[hk',← hay]
    linear_combination hbh
   have hbk:=(hp1_pair S T (mem_powerset.mp (haw S hS).1)
    (mem_powerset.mp (haw T hT).1) hne r hbf hbe hbj).1
   rw[hbk] at hbj;simpa using hbj
  have h1:=hax S1 S2 (by simp) (by simp) h12
  have h2:=hax S1 S3 (by simp) (by simp) h13
  exact h23 (z35 hA hg1 hg2 hg4 hg8 hdist
   (mem_powerset.mp (haw S2 (by simp)).1)
   (mem_powerset.mp (haw S3 (by simp)).1) (h1.trans h2.symm))
 have hbl:∀ q∈cosets,
  #(E.powerset.filter (fun S=>(QuotientAddGroup.mk (mark S):ZMod M ⧸ G)=q))=2→
  E.powerset.filter (fun S=>(QuotientAddGroup.mk (mark S):ZMod M ⧸ G)=q)⊆paired:=by
  intro q _ hc2 S hS;rcases card_eq_two.mp hc2 with ⟨X,Y,hXY,hXYeq⟩;have hbm:∀ Z∈({X,Y}:Finset (Finset (ZMod M))),
   Z∈E.powerset∧(QuotientAddGroup.mk (mark Z):ZMod M ⧸ G)=q:=fun Z hZ=>
   mem_filter.mp (hXYeq ▸ hZ)
  have h12:∀ U V:Finset (ZMod M),U∈({X,Y}:Finset (Finset (ZMod M)))→
   V∈({X,Y}:Finset (Finset (ZMod M)))→ U≠ V→ mark V=mark U+12*g:=by
   intro U V hU hV hne
   have hq:(QuotientAddGroup.mk (mark V - mark U):ZMod M ⧸ G)=0:=by
    rw[QuotientAddGroup.mk_sub,(hbm V hV).2,(hbm U hU).2,sub_self]
   rw[QuotientAddGroup.eq_zero_iff] at hq;rcases hq with ⟨k,hk⟩
   have h24:(24:ZMod M)*g=0:=by have h:=addOrderOf_nsmul_eq_zero g;rw[ho] at h;simpa[nsmul_eq_mul] using h
   set r:=(k.emod 24).toNat
   have hbj:mark V=mark U+(r:ZMod M)*g:=by
    have haz:k=24*(k / 24)+k.emod 24:=(Int.mul_ediv_add_emod k 24).symm
    have hnn:0≤ k.emod 24:=Int.emod_nonneg k (by omega)
    have hbc:(r:ZMod M)=((k.emod 24:ℤ):ZMod M):=by
     have:=Int.toNat_of_nonneg hnn;exact_mod_cast congrArg (Int.cast:ℤ→ ZMod M) this
    have hbh:mark V - mark U=(r:ZMod M)*g:=by
     have hk':mark V - mark U=k • g:=hk.symm;rw[hk',zsmul_eq_mul,haz];push_cast
     have hbd:(24:ZMod M)*((k / 24:ℤ):ZMod M)*g=0:=by rw[mul_assoc,mul_comm ((k / 24:ℤ):ZMod M) g,← mul_assoc,h24,zero_mul]
     rw[hbc,add_mul,hbd,zero_add]
    linear_combination hbh
   have hbe:r<24:=by
    have h1:=Int.emod_lt_of_pos k (by omega:(0:ℤ)<24)
    have h2:=Int.emod_nonneg k (by omega:(24:ℤ)≠0)
    have h3:(r:ℤ)=k.emod 24:=Int.toNat_of_nonneg h2
    have h4:(r:ℤ)<(24:ℤ):=by rw[h3];exact h1
    exact_mod_cast h4
   have hbf:0< r:=by
    by_contra h0;push Not at h0
    have hr0:r=0:=by omega
    rw[hr0] at hbj;simp only[Nat.cast_zero,zero_mul,add_zero] at hbj;exact hne (z35 hA hg1 hg2 hg4 hg8 hdist
     (mem_powerset.mp (hbm V hV).1) (mem_powerset.mp (hbm U hU).1) hbj).symm
   have hbk:=(hp1_pair U V (mem_powerset.mp (hbm U hU).1)
    (mem_powerset.mp (hbm V hV).1) hne r hbf hbe hbj).1
   rw[hbk] at hbj;simpa using hbj
  rw[hXYeq] at hS;simp only[mem_insert,mem_singleton] at hS;rcases hS with hSX | hSY
  · subst hSX;exact mem_filter.mpr ⟨(hbm S (by simp)).1,Y,(hbm Y (by simp)).1,hXY.symm,h12 S Y (by simp) (by simp) hXY⟩
  · subst hSY;exact mem_filter.mpr ⟨(hbm S (by simp)).1,X,(hbm X (by simp)).1,hXY,h12 S X (by simp) (by simp) hXY.symm⟩
 let c1:=cosets.filter (fun q=>#(E.powerset.filter (fun S=>(QuotientAddGroup.mk (mark S):ZMod M ⧸ G)=q))=1)
 let c2:=cosets.filter (fun q=>#(E.powerset.filter (fun S=>(QuotientAddGroup.mk (mark S):ZMod M ⧸ G)=q))=2)
 have hcos_part:#cosets=#c1+#c2:=by
  rw[← card_union_of_disjoint (disjoint_left.mpr fun q h1 h2=>by
   have e1:=(mem_filter.mp h1).2;have e2:=(mem_filter.mp h2).2;omega)]
  congr 1;ext q;simp only[c1,c2,mem_union,mem_filter]
  constructor
  · intro hq;have hle:=hau q hq
    have hne:(E.powerset.filter (fun S=>(QuotientAddGroup.mk (mark S):ZMod M ⧸ G)=q)).Nonempty:=by
     rcases mem_image.mp hq with ⟨S,hS,rfl⟩;exact ⟨S,mem_filter.mpr ⟨hS,rfl⟩⟩
    have hac:=card_pos.mpr hne;have h12:#(E.powerset.filter (fun S=>(QuotientAddGroup.mk (mark S):ZMod M ⧸ G)=q))=1∨
     #(E.powerset.filter (fun S=>(QuotientAddGroup.mk (mark S):ZMod M ⧸ G)=q))=2:=by omega
    rcases h12 with h | h;exact Or.inl ⟨hq,h⟩;exact Or.inr ⟨hq,h⟩
  · rintro (⟨hq,_⟩ | ⟨hq,_⟩) <;> exact hq
 have hpow_part:2^#E=#c1+2*#c2:=by
  have hbq:#E.powerset= ∑ q∈cosets,#(E.powerset.filter (fun S=>(QuotientAddGroup.mk (mark S):ZMod M ⧸ G)=q)):=by
   rw[← card_biUnion]
   · congr 1;ext S;simp only[cosets,mem_biUnion,mem_image,mem_filter];exact ⟨fun hS=>⟨QuotientAddGroup.mk (mark S),⟨S,hS,rfl⟩,hS,rfl⟩,fun ⟨_,_,hS,_⟩=>hS⟩
   · intro q1 _ q2 _ hne;refine disjoint_left.mpr fun S h1 h2=>hne ?_;rw[← (mem_filter.mp h1).2,(mem_filter.mp h2).2]
  rw[Finset.card_powerset] at hbq;rw[hbq]
  have hbr:cosets=c1∪c2:=by
   ext q;simp only[c1,c2,mem_union,mem_filter]
   constructor
   · intro hq;have hle:=hau q hq
     rcases mem_image.mp hq with ⟨S,hS,hSq⟩;have hac:0<#(E.powerset.filter (fun S=>(QuotientAddGroup.mk (mark S):ZMod M ⧸ G)=q)):=
      card_pos.mpr ⟨S,mem_filter.mpr ⟨hS,hSq⟩⟩
     have h12:#(E.powerset.filter (fun S=>(QuotientAddGroup.mk (mark S):ZMod M ⧸ G)=q))=1∨
      #(E.powerset.filter (fun S=>(QuotientAddGroup.mk (mark S):ZMod M ⧸ G)=q))=2:=by omega
     rcases h12 with h | h;exact Or.inl ⟨hq,h⟩;exact Or.inr ⟨hq,h⟩
   · rintro (⟨hq,_⟩ | ⟨hq,_⟩) <;> exact hq
  rw[hbr,sum_union (disjoint_left.mpr fun q h1 h2=>by
   have e1:=(mem_filter.mp h1).2;have e2:=(mem_filter.mp h2).2;omega)]
  rw[sum_congr rfl (fun q hq=>(mem_filter.mp hq).2),
   sum_congr rfl (fun q hq=>(mem_filter.mp hq).2)]
  rw[sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]
 have hbs:2*#c2≤#paired:=by
  have hbh:c2.biUnion (fun q=>E.powerset.filter (fun S=>(QuotientAddGroup.mk (mark S):ZMod M ⧸ G)=q))⊆paired:=
   biUnion_subset.mpr fun q hq=>hbl q (mem_filter.mp hq).1 (mem_filter.mp hq).2
  have haa:=card_le_card hbh;rw[card_biUnion (fun q1 _ q2 _ hne=>disjoint_left.mpr fun S h1 h2=>hne ?_)] at haa
  · rw[sum_congr rfl (fun q hq=>(mem_filter.mp hq).2)] at haa;simpa[mul_comm] using haa
  · rw[← (mem_filter.mp h1).2,(mem_filter.mp h2).2]
 have h4cos:3*2^#E≤4*#cosets:=by
  have hpQ:(2*#c2:ℚ)≤(1 / 2:ℚ)*(2:ℚ)^#E:=
   (by exact_mod_cast hbs:(2*#c2:ℚ)≤(#paired:ℚ)).trans haj
  have hnat:4*#c2≤2^#E:=by exact_mod_cast (by linarith:(4*#c2:ℚ)≤(2:ℚ)^#E)
  omega
 have hcos_M:24*#cosets≤ M:=by
  have hidx:#cosets≤ Nat.card (ZMod M ⧸ G):=by
   have:Fintype (ZMod M ⧸ G):=Fintype.ofFinite _
   calc #cosets≤ Fintype.card (ZMod M ⧸ G):=Finset.card_le_univ cosets
     _ = Nat.card (ZMod M ⧸ G):=(Nat.card_eq_fintype_card).symm
  have hlag:Nat.card (ZMod M ⧸ G)*Nat.card G=Nat.card (ZMod M):=
   AddSubgroup.index_mul_card G
  rw[hat,Nat.card_zmod] at hlag;omega
 have hpow4:2^#A=16*2^#E:=by
  rw[c]
  have h4:4≤#A:=by
   have:=card_le_card b;rwa [a] at this
  conv_lhs=>rw[show #A=4+(#A - 4) by omega,pow_add]
  norm_num
 omega
lemma z38 {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A) (hM:M<2^#A)
 {g:ZMod M} (hg1:g∈A) (hg2:2*g∈A) (hg4:4*g∈A) (hg8:8*g∈A)
 (h16:16*g∉A) (h16_0:16*g≠0)
 (hdist:g≠2*g∧g≠4*g∧g≠8*g∧2*g≠4*g∧2*g≠8*g∧4*g≠8*g) :
 25≤ addOrderOf g:=by
 classical
 set C:Finset (ZMod M):={g,2*g,4*g,8*g}
 set E:Finset (ZMod M):=A\C
 have a:C⊆A:=by
  intro x hx;simp only[C,mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl | rfl | rfl <;> assumption
 have b:#C=4:=by
  simp only[C]
  rw[card_insert_of_notMem (by simp[hdist.1,hdist.2.1,hdist.2.2.1]),
   card_insert_of_notMem (by simp[hdist.2.2.2.1,hdist.2.2.2.2.1]),
   card_insert_of_notMem (by simp[hdist.2.2.2.2.2]),card_singleton]
 have c: ∑ x∈C,x=15*g:=by
  simp only[C]
  rw[sum_insert (by simp[hdist.1,hdist.2.1,hdist.2.2.1]),
   sum_insert (by simp[hdist.2.2.2.1,hdist.2.2.2.2.1]),
   sum_insert (by simp[hdist.2.2.2.2.2]),sum_singleton];ring
 set o:=addOrderOf g
 have ho_pos:0< o:=addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite g)
 have d:(o:ZMod M)*g=0:=by simpa[o,nsmul_eq_mul] using addOrderOf_nsmul_eq_zero g
 have e:∀ v:ℕ,(v:ZMod M)*g=15*g→ v≠15→
  payB v 4=true→ False:=by
  intro v hv hne hpay;rcases z31 hpay with ⟨c1,c2,c4,c8,hct,hcv⟩
  let m:ZMod M→ℕ:=fun x=>
   (if x=g then c1 else 0)+(if x=2*g then c2 else 0)+
   (if x=4*g then c4 else 0)+(if x=8*g then c8 else 0)
  have f: ∑ x∈A,m x=#C:=by
   have: ∑ x∈A,m x= ∑ x∈C,m x:=by
    symm;refine sum_subset a fun x _ hxC=>?_
    simp[m,show x≠ g from fun h=>hxC (by simp[C,h]),
     show x≠2*g from fun h=>hxC (by simp[C,h]),
     show x≠4*g from fun h=>hxC (by simp[C,h]),
     show x≠8*g from fun h=>hxC (by simp[C,h])]
   rw[this,b];simp only[m,sum_add_distrib,Finset.sum_ite_eq',
    show g∈C by simp[C],show 2*g∈C by simp[C],
    show 4*g∈C by simp[C],show 8*g∈C by simp[C],ite_true]
   exact hct
  have j: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈C,x:=by
   have: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈C,(m x:ZMod M)*x:=by
    symm;refine sum_subset a fun x _ hxC=>?_
    simp[m,show x≠ g from fun h=>hxC (by simp[C,h]),
     show x≠2*g from fun h=>hxC (by simp[C,h]),
     show x≠4*g from fun h=>hxC (by simp[C,h]),
     show x≠8*g from fun h=>hxC (by simp[C,h])]
   rw[this,c];have l: ∑ x∈C,(m x:ZMod M)*x=
    ∑ x∈C,((if x=g then (c1:ZMod M)*x else 0)+
     (if x=2*g then (c2:ZMod M)*x else 0)+
     (if x=4*g then (c4:ZMod M)*x else 0)+
     (if x=8*g then (c8:ZMod M)*x else 0)):=
    sum_congr rfl fun x _ => by dsimp[m];split_ifs <;> push_cast <;> ring
   rw[l];simp only[sum_add_distrib,Finset.sum_ite_eq',
    show g∈C by simp[C],show 2*g∈C by simp[C],
    show 4*g∈C by simp[C],show 8*g∈C by simp[C],ite_true]
   have:(c1:ZMod M)*g+(c2:ZMod M)*(2*g)+(c4:ZMod M)*(4*g)+
    (c8:ZMod M)*(8*g)=((c1+2*c2+4*c4+8*c8:ℕ):ZMod M)*g:=by push_cast;ring
   rw[this,hcv,hv]
  have n:=z2 hA a m f j;have h1:=n g hg1;have h2:=n (2*g) hg2;have h4:=n (4*g) hg4;have h8:=n (8*g) hg8
  have hc1:c1=1:=by simpa[m,C,hdist.1,hdist.2.1,hdist.2.2.1] using h1
  have hc2:c2=1:=by simpa[m,C,hdist.1.symm,hdist.2.2.2.1,hdist.2.2.2.2.1] using h2
  have hc4:c4=1:=by simpa[m,C,hdist.2.1.symm,hdist.2.2.2.1.symm,hdist.2.2.2.2.2] using h4
  have hc8:c8=1:=by simpa[m,C,hdist.2.2.1.symm,hdist.2.2.2.2.1.symm,hdist.2.2.2.2.2.symm] using h8
  omega
 by_contra hlt;push Not at hlt
 have h12:12≤ o:=by
  by_contra hlo;push Not at hlo
  exact e (15 - o) (by
   have:((15 - o:ℕ):ZMod M)=15 - (o:ZMod M):=Nat.cast_sub (by omega)
   rw[this,sub_mul,d,sub_zero]) (by omega) (by interval_cases o <;> decide)
 by_cases ho12:o=12
 · have p:(12:ZMod M)*g=0:=by simpa[ho12] using d
   exact h16 (by rw[show 16*g=4*g+(12:ZMod M)*g by ring,p,add_zero];exact hg4)
 by_cases ho13:o=13
 · have q:(13:ZMod M)*g=0:=by simpa[ho13] using d
   exact e 28 (by change (28:ZMod M)*g=15*g;rw[show (28:ZMod M)*g=15*g+(13:ZMod M)*g by ring,q,add_zero])
    (by omega) (by decide)
 by_cases ho14:o=14
 · have s:(14:ZMod M)*g=0:=by simpa[ho14] using d
   exact h16 (by rw[show 16*g=2*g+(14:ZMod M)*g by ring,s,add_zero];exact hg2)
 by_cases ho15:o=15
 · have t:(15:ZMod M)*g=0:=by simpa[ho15] using d
   exact h16 (by rw[show 16*g=g+(15:ZMod M)*g by ring,t,add_zero];exact hg1)
 by_cases ho16:o=16
 · have u:(16:ZMod M)*g=0:=by simpa[ho16] using d
   exact h16_0 u
 by_cases hai:o=24
 · refine z37 hA hM hg1 hg2 hg4 hg8 hdist hai ?_;intro S T hS hT hne m hm0 hmlt hstep;have w:=z36 hA hg1 hg2 hg4 hg8 hdist hS hT hne hm0 hstep
   have y: ∑ x∈S,x - (#S:ZMod M)*g=(∑ x∈T,x - (#T:ZMod M)*g)+((24 - m:ℕ):ZMod M)*g:=by
    have z:(24:ZMod M)*g=0:=by simpa[hai] using d
    rw[Nat.cast_sub hmlt.le,sub_mul,show ((24:ℕ):ZMod M)*g=0 by simpa using z,hstep];ring
   have ha:=z36 hA hg1 hg2 hg4 hg8 hdist hT hS (Ne.symm hne) (by omega) y
   have hm12_f:12≤ m:=by
    simp only[p1B,Bool.and_eq_true] at w;have h:=w.1.1.1;exact Nat.ble_eq.mp h
   have hm12_b:12≤24 - m:=by
    simp only[p1B,Bool.and_eq_true] at ha;have h:=ha.1.1.1;exact Nat.ble_eq.mp h
   have hb:m=12:=by omega
   refine ⟨hb,?_⟩
   have h7_f:7*((#T:ℤ) - #S)< m:=by
    simp only[p1B,Bool.and_eq_true] at w;have h:=w.1.1.2;cases hs:(m:ℤ) - 7*((#T:ℤ) - #S) with
    | negSucc _ => rw[hs] at h;simp at h
    | ofNat k=>rw[hs] at h;simp only[Nat.blt_eq] at h;have hk:(k:ℤ)=(m:ℤ) - 7*((#T:ℤ) - #S):=hs.symm;omega
   have h7_b:7*((#S:ℤ) - #T)<24 - m:=by
    simp only[p1B,Bool.and_eq_true] at ha;have h:=ha.1.1.2;cases hs:((24 - m:ℕ):ℤ) - 7*((#S:ℤ) - #T) with
    | negSucc _ => rw[hs] at h;simp at h
    | ofNat k=>rw[hs] at h;simp only[Nat.blt_eq] at h;have hk:(k:ℤ)=((24 - m:ℕ):ℤ) - 7*((#S:ℤ) - #T):=hs.symm;omega
   have hd_lo:(#T:ℤ) - #S≤1:=by omega
   have hd_hi:(#S:ℤ) - #T≤1:=by omega
   have hc:z16 (12,1) (0,0)=true:=by decide
   have hd:∀ S' T':Finset (ZMod M),S' ⊆E→ T' ⊆E→ S' ≠ T' →
    ∑ x∈T',x - (#T':ZMod M)*g=(∑ x∈S',x - (#S':ZMod M)*g)+(12:ZMod M)*g→
    (#T':ℤ) - #S' ≠1:=fun S' T' hS' hT' hne' hs' h1=>by
    have hp:=z36 hA hg1 hg2 hg4 hg8 hdist hS' hT' hne' (by omega:0<12) (by simpa using hs')
    simp only[p1B,Bool.and_eq_true,Bool.not_eq_true'] at hp
    have he:z16 (12,1) (0,0)=false:=by
     simpa[h1] using hp.1.2
    rw[hc] at he;cases he
   by_contra hne_c
   rcases lt_or_gt_of_ne hne_c with hlt_c | hgt_c
   · exact hd T S hT hS (Ne.symm hne) (by rw[show 24 - m=12 by omega] at y;simpa using y) (by omega)
   · exact hd S T hS hT hne (by rw[hb] at hstep;simpa using hstep) (by omega)
 ·
  have ho17:17≤ o:=by omega
  have hf:(0:ℤ)< o:=by omega
  let G:AddSubgroup (ZMod M):=AddSubgroup.zmultiples g
  let mark:Finset (ZMod M)→ ZMod M:=fun S=> ∑ x∈S,x - (#S:ZMod M)*g
  have hg:Set.InjOn (fun S=>(QuotientAddGroup.mk (mark S):ZMod M ⧸ G)) (E.powerset:Set (Finset (ZMod M))):=by
   intro S hS T hT hq
   by_contra hne
   have hh:=mem_powerset.mp hS;have hi:=mem_powerset.mp hT
   have hj:(QuotientAddGroup.mk (mark T - mark S):ZMod M ⧸ G)=0:=by
    dsimp only at hq;rw[QuotientAddGroup.mk_sub,hq,sub_self]
   rw[QuotientAddGroup.eq_zero_iff] at hj;rcases hj with ⟨k,hk⟩
   set r:=(k.emod (o:ℤ)).toNat
   have hb:mark T=mark S+(r:ZMod M)*g:=by
    have hl:k=(o:ℤ)*(k / (o:ℤ))+k.emod (o:ℤ):=(Int.mul_ediv_add_emod k (o:ℤ)).symm
    have hnn:0≤ k.emod (o:ℤ):=Int.emod_nonneg k (by omega)
    have hn:(r:ZMod M)=((k.emod (o:ℤ):ℤ):ZMod M):=by
     have:(r:ℤ)=k.emod (o:ℤ):=Int.toNat_of_nonneg hnn
     rw[← this];push_cast;rfl
    have:mark T - mark S=(r:ZMod M)*g:=by
     have hkz:k • g=(k:ZMod M)*g:=zsmul_eq_mul g k;have hk':mark T - mark S=k • g:=hk.symm
     have hoz:(o:ZMod M)*((k / (o:ℤ):ℤ):ZMod M)*g=0:=by
      rw[mul_assoc,mul_comm ((k / (o:ℤ):ℤ):ZMod M) g,← mul_assoc,d,zero_mul]
     rw[hk',hkz,hl];push_cast;rw[hn,add_mul,hoz,zero_add]
    linear_combination this
   have hu:r< o:=by
    have h1:=Int.emod_lt_of_pos k hf
    have h2:=Int.emod_nonneg k (by omega:(o:ℤ)≠0)
    have hw:(r:ℤ)=k.emod (o:ℤ):=Int.toNat_of_nonneg h2
    have h4:(r:ℤ)<(o:ℤ):=by rw[hw];exact h1
    exact_mod_cast h4
   have hy:0< r:=by
    by_contra h0;push Not at h0
    have hr0:r=0:=by omega
    rw[hr0] at hb;simp only[Nat.cast_zero,zero_mul,add_zero] at hb;exact hne (z35 hA hg1 hg2 hg4 hg8 hdist hi hh hb).symm
   by_cases h11:r≤11
   · have hp:=z36 hA hg1 hg2 hg4 hg8 hdist hh hi hne hy hb;simp only[p1B,Bool.and_eq_true] at hp
     have:=Nat.ble_eq.mp hp.1.1.1;omega
   · have haa:mark S=mark T+((o - r:ℕ):ZMod M)*g:=by
      rw[Nat.cast_sub hu.le,sub_mul,d,hb];ring
     have hp:=z36 hA hg1 hg2 hg4 hg8 hdist hi hh (Ne.symm hne) (by omega) haa
     simp only[p1B,Bool.and_eq_true] at hp
     have:=Nat.ble_eq.mp hp.1.1.1;omega
  have hcard_q:2^#E≤ Nat.card (ZMod M ⧸ G):=by
   have:Fintype (ZMod M ⧸ G):=Fintype.ofFinite _
   calc 2^#E=#E.powerset:=(Finset.card_powerset E).symm
     _ = #(E.powerset.image (fun S=>(QuotientAddGroup.mk (mark S):ZMod M ⧸ G))):=
         (card_image_of_injOn hg).symm
     _≤ Fintype.card (ZMod M ⧸ G):=Finset.card_le_univ _
     _ = Nat.card (ZMod M ⧸ G):=(Nat.card_eq_fintype_card).symm
  have hlag:Nat.card (ZMod M ⧸ G)*Nat.card G=Nat.card (ZMod M):=
   AddSubgroup.index_mul_card G
  rw[show Nat.card G=o from Nat.card_zmultiples g,Nat.card_zmod] at hlag
  have hac:#E=#A - 4:=by rw[Finset.card_sdiff_of_subset a,b]
  have h4:4≤#A:=by have:=card_le_card a;rwa [b] at this
  have hpow4:2^#A=16*2^#E:=by
   rw[hac];conv_lhs=>rw[show #A=4+(#A - 4) by omega,pow_add];norm_num
  nlinarith
lemma z39 {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A)
 {g:ZMod M} (hg1:g∈A) (hg2:2*g∈A) (hg4:4*g∈A) (hg8:8*g∈A)
 (h16:16*g∉A) (_h16_0:16*g≠0)
 (hdist:g≠2*g∧g≠4*g∧g≠8*g∧2*g≠4*g∧2*g≠8*g∧4*g≠8*g)
 (ho25:25≤ addOrderOf g)
 {R:Finset (ZMod M)} (hRE:R⊆A\({g,2*g,4*g,8*g}:Finset (ZMod M)))
 {f:Finset (ZMod M)→ Finset (ZMod M)}
 (hf_sub:∀ S⊆A\({g,2*g,4*g,8*g}:Finset (ZMod M)),f S⊆A\({g,2*g,4*g,8*g}:Finset (ZMod M)))
 (mg:Finset (ZMod M)→ℕ)
 (hf_mark:∀ S⊆A\({g,2*g,4*g,8*g}:Finset (ZMod M)),
  (∑ x∈f S,x - (#(f S):ZMod M)*g)=(∑ x∈S,x - (#S:ZMod M)*g)+(mg S:ZMod M)*g) :
 let E:=A\({g,2*g,4*g,8*g}:Finset (ZMod M))
 let rOf:=fun S=>((mg S:ℤ),(#(f S):ℤ) - (#S:ℤ))
 (∀ S⊆E,z18 (rOf S)>0→(S\f S).Nonempty)∧
 (∀ i∈E,i∉R→ i∉f (insert i R)→
  z16 (rOf (insert i R)) (rOf R)=false∧
  (z16 (rOf R) (rOf (insert i R))=true→ i∈f R))∧
 (∀ i∈E,∀ j∈E,i∉R→ j∉R→ i≠ j→
  i∉f (insert i R)→ j∉f (insert j R)→
  z16 (rOf (insert i R)) (rOf (insert j R))=true→ j∈f (insert i R))∧
 (∀ i∈E,∀ j∈E,i∉R→ j∉R→ i≠ j→
  i∉f (insert i R)→ j∉f (insert j R)→
  12≤ mg R→ mg R<45→12≤ mg (insert i R)→ mg (insert i R)≤15→
  12≤ mg (insert j R)→ mg (insert j R)≤15→
  z16 (rOf (insert i R)) (rOf (insert j R))=true→
  z16 (rOf (insert j R)) (rOf (insert i R))=true→
  z16 (rOf R) ((rOf (insert i R)).1+(rOf (insert j R)).1,(rOf (insert i R)).2+(rOf (insert j R)).2)=true→
  z1d (rOf R) ((rOf (insert i R)).1+(rOf (insert j R)).1,(rOf (insert i R)).2+(rOf (insert j R)).2)=true→
  ((insert i R\f (insert i R))∩(insert j R\f (insert j R))∩f R).Nonempty):=by
 classical
 set E:=A\({g,2*g,4*g,8*g}:Finset (ZMod M))
 let rOf:=fun S=>((mg S:ℤ),(#(f S):ℤ) - (#S:ℤ))
 have c:∀ (X:Finset (ZMod M)),X⊆E→
  ∑ x∈E,((if x∈X then 1 else 0:ℕ):ZMod M)*(x - g)= ∑ x∈X,x - (#X:ZMod M)*g:=fun X hX=>by
  have: ∑ x∈E,((if x∈X then 1 else 0:ℕ):ZMod M)*(x - g)= ∑ x∈X,(x - g):=by
   have h1: ∑ x∈E,((if x∈X then 1 else 0:ℕ):ZMod M)*(x - g)= ∑ x∈E,if x∈X then (x - g) else 0:=
    sum_congr rfl fun x _ => by by_cases hx:x∈X <;> simp[hx]
   rw[h1,← sum_subset (f:=fun x=>if x∈X then (x - g) else 0) hX fun x _ hx=>if_neg hx];exact sum_congr rfl fun x hx=>if_pos hx
  rw[this,sum_sub_distrib,sum_const,nsmul_eq_mul]
 have d:∀ (X:Finset (ZMod M)),X⊆E→
  ∑ x∈E,((if x∈X then 1 else 0:ℕ):ℤ)=(#X:ℤ):=fun X hX=>by
  have: ∑ x∈E,(if x∈X then 1 else 0:ℕ)=#X:=by
   have h1: ∑ x∈X,(if x∈X then 1 else 0:ℕ)= ∑ x∈E,(if x∈X then 1 else 0:ℕ):=
    sum_subset hX fun x _ hx=>if_neg hx
   rw[← h1,sum_congr rfl fun x hx=>if_pos hx,sum_const,smul_eq_mul,mul_one]
  exact_mod_cast this
 have k:∀ (a b:ℤ×ℤ) (e:ℤ),e=a.2 - b.2→
  z16 a b=true→ z15 (15+(a.1 - b.1)+e) (4+e)=true:=fun a b e he h=>by
  unfold z16 at h;rw[he];convert h using 2 <;> ring
 have l:∀ i∈E,∀ j∈E,i∉R→ j∉R→ i≠ j→
  i∉f (insert i R)→ j∉f (insert j R)→
  z16 (rOf (insert i R)) (rOf (insert j R))=true→ j∈f (insert i R):=by
  intro i hiE j hjE hiR hjR hij hni_fi _ hT
  by_contra hnj_fi
  have m:insert i R⊆E:=Finset.insert_subset hiE hRE;have n:insert j R⊆E:=Finset.insert_subset hjE hRE;have o:insert j (f (insert i R))⊆E:=Finset.insert_subset hjE (hf_sub _ m)
  let mult:ZMod M→ℕ:=fun x=>(if x∈f (insert j R) then 1 else 0)+(if x=i then 1 else 0)
  have p: ∑ x∈E,(mult x:ZMod M)*(x - g)=
   (∑ x∈f (insert j R),x - (#(f (insert j R)):ZMod M)*g)+(i - g):=by
   simp only[mult,Nat.cast_add,add_mul,sum_add_distrib];rw[c _ (hf_sub _ n)];congr 1;have h1: ∑ x∈E,((if x=i then 1 else 0:ℕ):ZMod M)*(x - g)= ∑ x∈E,if x=i then (x - g) else 0:=
    sum_congr rfl fun x _ => by by_cases hx:x=i <;> simp[hx]
   rw[h1,Finset.sum_ite_eq'];simp[hiE]
  have q: ∑ x∈E,(mult x:ℤ)=(#(f (insert j R)):ℤ)+1:=by
   simp only[mult,Nat.cast_add,sum_add_distrib];rw[d _ (hf_sub _ n)];have h1: ∑ x∈E,((if x=i then 1 else 0:ℕ):ℤ)= ∑ x∈E,if x=i then (1:ℤ) else 0:=
    sum_congr rfl fun x _ => by by_cases hx:x=i <;> simp[hx]
   rw[h1,Finset.sum_ite_eq'];simp[hiE]
  have r:(∑ x∈insert j (f (insert i R)),x - (#(insert j (f (insert i R))):ZMod M)*g) -
   ∑ x∈E,(mult x:ZMod M)*(x - g)=((mg (insert i R):ℤ) - (mg (insert j R):ℤ):ZMod M)*g:=by
   rw[p,sum_insert hnj_fi,card_insert_of_notMem hnj_fi];have h1:=hf_mark (insert i R) m;have h2:=hf_mark (insert j R) n;rw[sum_insert hiR,card_insert_of_notMem hiR] at h1;rw[sum_insert hjR,card_insert_of_notMem hjR] at h2;push_cast at h1 h2 ⊢;linear_combination h1 - h2
  have s:z15 (15+((mg (insert i R):ℤ) - mg (insert j R))+
   ((#(insert j (f (insert i R))):ℤ) - ∑ x∈E,(mult x:ℤ)))
   (4+((#(insert j (f (insert i R))):ℤ) - ∑ x∈E,(mult x:ℤ)))=true:=by
   refine k (rOf (insert i R)) (rOf (insert j R)) _ ?_ hT;rw[q,card_insert_of_notMem hnj_fi];dsimp[rOf];rw[card_insert_of_notMem hiR,card_insert_of_notMem hjR];push_cast;ring
  have ⟨heq,_⟩:=z34 hA hg1 hg2 hg4 hg8 hdist o mult
   ((mg (insert i R):ℤ) - mg (insert j R)) (by simpa[E] using r) (by simpa[E] using s)
  have t:=heq i hiE
  have u:i∉insert j (f (insert i R)):=by simp[hij,hni_fi]
  simp[mult,u] at t
 refine ⟨?_,?_,l,?_⟩
 ·
  intro S hS hw
  by_contra hemp;rw[Finset.not_nonempty_iff_eq_empty,sdiff_eq_empty_iff_subset] at hemp
  have hd_le:(#(f S):ℤ) - (#S:ℤ)≥0:=by have:=card_le_card hemp;omega
  have v:rOf S=(12,0)∨rOf S=(14,0)∨rOf S=(15,0)∨rOf S=(15,1):=by
   have w:z18 ((mg S:ℤ),(#(f S):ℤ) - #S)≠0:=Nat.ne_of_gt hw;have z:((mg S:ℤ),(#(f S):ℤ) - #S)∈
    ([(12,-1),(12,0),(13,-1),(14,0),(15,0),(15,1)]:List (ℤ×ℤ)):=by
    by_contra hn;apply w;unfold z18
    simp only[List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
    split <;> rename_i heq
    · exfalso;exact hn.1 heq
    · exfalso;exact hn.2.1 heq
    · exfalso;exact hn.2.2.1 heq
    · exfalso;exact hn.2.2.2.1 heq
    · exfalso;exact hn.2.2.2.2.1 heq
    · exfalso;exact hn.2.2.2.2.2 heq
    · rfl
   simp only[List.mem_cons,List.not_mem_nil,or_false] at z;dsimp[rOf];rcases z with h | h | h | h | h | h
   · have:=congrArg Prod.snd h;omega
   · left;exact h
   · have:=congrArg Prod.snd h;omega
   · right;left;exact h
   · right;right;left;exact h
   · right;right;right;exact h
  have ha: ∑ x∈f S\S,x - (#(f S\S):ZMod M)*g=(mg S:ZMod M)*g:=by
   have h1: ∑ x∈f S\S,x+ ∑ x∈S,x= ∑ x∈f S,x:=by simpa using Finset.sum_sdiff hemp (f:=id)
   have hm:=hf_mark S hS;rw[Finset.card_sdiff_of_subset hemp,Nat.cast_sub (card_le_card hemp)];linear_combination hm+h1
  rcases v with h | h | h | h
  · have hc:mg S=12:=by have:=congrArg Prod.fst h;dsimp[rOf] at this;omega
    have hd:#(f S)=#S:=by have:=congrArg Prod.snd h;dsimp[rOf] at this;omega
    have h12:(12:ZMod M)*g=0:=by
     have r:=hf_mark S hS;rw[(eq_of_subset_of_card_le hemp hd.le).symm,hc] at r
     have hg:((12:ℕ):ZMod M)*g=0:=by linear_combination -r
     simpa using hg
    exact h16 (by rw[show 16*g=4*g+(12:ZMod M)*g by ring,h12,add_zero];exact hg4)
  · have hh:mg S=14:=by have:=congrArg Prod.fst h;dsimp[rOf] at this;omega
    have hd:#(f S)=#S:=by have:=congrArg Prod.snd h;dsimp[rOf] at this;omega
    have h14:(14:ZMod M)*g=0:=by
     have r:=hf_mark S hS;rw[(eq_of_subset_of_card_le hemp hd.le).symm,hh] at r
     have hj:((14:ℕ):ZMod M)*g=0:=by linear_combination -r
     simpa using hj
    exact h16 (by rw[show 16*g=2*g+(14:ZMod M)*g by ring,h14,add_zero];exact hg2)
  · have hk:mg S=15:=by have:=congrArg Prod.fst h;dsimp[rOf] at this;omega
    have hd:#(f S)=#S:=by have:=congrArg Prod.snd h;dsimp[rOf] at this;omega
    have h15:(15:ZMod M)*g=0:=by
     have r:=hf_mark S hS;rw[(eq_of_subset_of_card_le hemp hd.le).symm,hk] at r
     have ho:((15:ℕ):ZMod M)*g=0:=by linear_combination -r
     simpa using ho
    exact h16 (by rw[show 16*g=g+(15:ZMod M)*g by ring,h15,add_zero];exact hg1)
  · have hk:mg S=15:=by have:=congrArg Prod.fst h;dsimp[rOf] at this;omega
    have hd1:#(f S\S)=1:=by
     have:=congrArg Prod.snd h;dsimp[rOf] at this;rw[Finset.card_sdiff_of_subset hemp];omega
    rcases card_eq_one.mp hd1 with ⟨y,hy⟩;have hq:y∈f S:=(mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).1;rw[hy,sum_singleton,card_singleton,hk] at ha
    exact h16 ((show y=16*g by linear_combination ha) ▸ (mem_sdiff.mp (hf_sub S hS hq)).1)
 ·
  intro i hiE hiR hni_fi;have m:insert i R⊆E:=Finset.insert_subset hiE hRE;have hs:#(insert i R)=#R+1:=card_insert_of_notMem hiR;have ht: ∑ x∈insert i R,x=i+ ∑ x∈R,x:=sum_insert hiR;have hu:(∑ x∈f (insert i R),x - (#(f (insert i R)):ZMod M)*g) -
   (∑ x∈f R,x - (#(f R):ZMod M)*g+(i - g))=
   ((mg (insert i R):ℤ) - (mg R:ℤ):ZMod M)*g:=by
   have h1:=hf_mark (insert i R) m;have h2:=hf_mark R hRE;rw[ht,hs] at h1;push_cast at h1 ⊢;linear_combination h1 - h2
  refine ⟨?_,?_⟩
  · cases hb:z16 (rOf (insert i R)) (rOf R)
    · rfl
    · exfalso
      let mult:ZMod M→ℕ:=fun x=>(if x∈f R then 1 else 0)+(if x=i then 1 else 0)
      have p: ∑ x∈E,(mult x:ZMod M)*(x - g)=
       (∑ x∈f R,x - (#(f R):ZMod M)*g)+(i - g):=by
       simp only[mult,Nat.cast_add,add_mul,sum_add_distrib];rw[c (f R) (hf_sub R hRE)];congr 1;have h1: ∑ x∈E,((if x=i then 1 else 0:ℕ):ZMod M)*(x - g)= ∑ x∈E,if x=i then (x - g) else 0:=
        sum_congr rfl fun x _ => by by_cases hx:x=i <;> simp[hx]
       rw[h1,Finset.sum_ite_eq'];simp[hiE]
      have q: ∑ x∈E,(mult x:ℤ)=(#(f R):ℤ)+1:=by
       simp only[mult,Nat.cast_add,sum_add_distrib];rw[d (f R) (hf_sub R hRE)];have h1: ∑ x∈E,((if x=i then 1 else 0:ℕ):ℤ)= ∑ x∈E,if x=i then (1:ℤ) else 0:=
        sum_congr rfl fun x _ => by by_cases hx:x=i <;> simp[hx]
       rw[h1,Finset.sum_ite_eq'];simp[hiE]
      have s:=k (rOf (insert i R)) (rOf R) ((#(f (insert i R)):ℤ) - ∑ x∈E,(mult x:ℤ))
       (by rw[q];dsimp[rOf];rw[card_insert_of_notMem hiR];push_cast;ring) hb
      have ⟨heq,_⟩:=z34 hA hg1 hg2 hg4 hg8 hdist (hf_sub (insert i R) m) mult
       ((mg (insert i R):ℤ) - mg R) (by rw[p];simpa[E] using hu) (by simpa[E] using s)
      have t:=heq i hiE;simp[mult,hni_fi] at t
  · intro hT;by_contra hni
    let mult:ZMod M→ℕ:=fun x=>if x∈f (insert i R) then 1 else 0
    have hv:insert i (f R)⊆E:=Finset.insert_subset hiE (hf_sub R hRE);have hz:(∑ x∈insert i (f R),x - (#(insert i (f R)):ZMod M)*g) -
     ∑ x∈E,(mult x:ZMod M)*(x - g)=((mg R:ℤ) - (mg (insert i R):ℤ):ZMod M)*g:=by
     rw[c _ (hf_sub (insert i R) m),sum_insert hni,card_insert_of_notMem hni];push_cast at hu ⊢;linear_combination -hu
    have s:=k (rOf R) (rOf (insert i R)) ((#(insert i (f R)):ℤ) - ∑ x∈E,(mult x:ℤ))
     (by rw[d _ (hf_sub (insert i R) m),card_insert_of_notMem hni];dsimp[rOf];rw[card_insert_of_notMem hiR];push_cast;ring) hT
    have ⟨heq,_⟩:=z34 hA hg1 hg2 hg4 hg8 hdist hv mult
     ((mg R:ℤ) - mg (insert i R)) (by simpa[E] using hz) (by simpa[E] using s)
    have t:=heq i hiE;simp[mult,hni_fi] at t
 ·
  intro i hiE j hjE hiR hjR hij hni_fi hnj_fj hmR_lo hmR hmi_lo hmi_hi hmj_lo hmj_hi hT1 hT2 hTr hne
  by_contra hemp;rw[Finset.not_nonempty_iff_eq_empty] at hemp
  have haa:j∈f (insert i R):=l i hiE j hjE hiR hjR hij hni_fi hnj_fj hT1;have hab:i∈f (insert j R):=l j hjE i hiE hjR hiR hij.symm hnj_fj hni_fi hT2;have m:insert i R⊆E:=Finset.insert_subset hiE hRE;have n:insert j R⊆E:=Finset.insert_subset hjE hRE
  let ind:Finset (ZMod M)→ ZMod M→ℤ:=fun X x=>if x∈X then 1 else 0
  let vZ:ZMod M→ℤ:=fun x=>
   1+(ind (f (insert i R)) x - ind (insert i R) x)+
    (ind (f (insert j R)) x - ind (insert j R) x) -
    (ind (f R) x - ind R x)
  have h01:∀ (X:Finset (ZMod M)) (x:ZMod M),0≤ ind X x∧ind X x≤1:=fun X x=>by
   dsimp[ind];by_cases hx:x∈X <;> simp[hx]
  have had:∀ x∈E,0≤ vZ x:=fun x _ => by
   dsimp[vZ];have b1:=h01 (f (insert i R)) x;have b2:=h01 (f (insert j R)) x;have b3:=h01 (f R) x;by_cases hxi:x=i
   · have:ind (insert i R) x=1:=by simp[ind,hxi]
     have:ind (insert j R) x=0:=by simp[ind,hxi,hij,hiR]
     have:ind (f (insert j R)) x=1:=by simp[ind,hxi,hab]
     have:ind R x=0:=by simp[ind,hxi,hiR]
     omega
   · by_cases hxj:x=j
     · have:ind (insert j R) x=1:=by simp[ind,hxj]
       have:ind (insert i R) x=0:=by simp[ind,hxj,hij.symm,hjR]
       have:ind (f (insert i R)) x=1:=by simp[ind,hxj,haa]
       have:ind R x=0:=by simp[ind,hxj,hjR]
       omega
     · by_cases hxR:x∈R
       · have hsi:ind (insert i R) x=1:=by simp[ind,hxR]
         have hsj:ind (insert j R) x=1:=by simp[ind,hxR]
         have hr:ind R x=1:=by simp[ind,hxR]
         by_cases hfr:x∈f R
         · have u:x∈f (insert i R)∨x∈f (insert j R):=by
            by_contra hno;push Not at hno
            have z:x∈(insert i R\f (insert i R))∩(insert j R\f (insert j R))∩f R:=by
             simp[hxR,hfr,hno.1,hno.2]
            rw[hemp] at z;cases z
           rcases u with h1 | h2
           · have:ind (f (insert i R)) x=1:=by simp[ind,h1]
             omega
           · have:ind (f (insert j R)) x=1:=by simp[ind,h2]
             omega
         · have:ind (f R) x=0:=by simp[ind,hfr]
           omega
       · have:ind (insert i R) x=0:=by simp[ind,hxi,hxR]
         have:ind (insert j R) x=0:=by simp[ind,hxj,hxR]
         have:ind R x=0:=by simp[ind,hxR]
         omega
  let mult:ZMod M→ℕ:=fun x=>(vZ x).toNat
  have hae:∀ x∈E,(mult x:ℤ)=vZ x:=fun x hx=>Int.toNat_of_nonneg (had x hx)
  have haf:∀ (X:Finset (ZMod M)),X⊆E→ ∑ x∈E,ind X x=(#X:ℤ):=fun X hX=>by
   simpa[ind] using d X hX
  have hag:∀ (X:Finset (ZMod M)),X⊆E→ ∑ x∈E,(ind X x:ZMod M)*(x - g)= ∑ x∈X,x - (#X:ZMod M)*g:=fun X hX=>by
   simpa[ind] using c X hX
  have q: ∑ x∈E,(mult x:ℤ)=(#E:ℤ)+((#(f (insert i R)):ℤ) - #(insert i R))+
   ((#(f (insert j R)):ℤ) - #(insert j R)) - ((#(f R):ℤ) - #R):=by
   rw[sum_congr rfl hae];simp only[vZ,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one];rw[haf _ (hf_sub _ m),haf _ m,haf _ (hf_sub _ n),haf _ n,
    haf _ (hf_sub _ hRE),haf _ hRE]
  have p: ∑ x∈E,(mult x:ZMod M)*(x - g)=
   (∑ x∈E,x - (#E:ZMod M)*g)+
   ((mg (insert i R):ZMod M)+(mg (insert j R):ZMod M) - (mg R:ZMod M))*g:=by
   have hah: ∑ x∈E,(mult x:ZMod M)*(x - g)= ∑ x∈E,(vZ x:ZMod M)*(x - g):=
    sum_congr rfl fun x hx=>by
     have hmv:(mult x:ZMod M)=(vZ x:ZMod M):=by
      have:=congrArg (Int.cast:ℤ→ ZMod M) (hae x hx);simpa using this
     rw[hmv]
   rw[hah];have hexp: ∑ x∈E,(vZ x:ZMod M)*(x - g)=
    (∑ x∈E,(x - g))+
    (∑ x∈E,(ind (f (insert i R)) x:ZMod M)*(x - g) - ∑ x∈E,(ind (insert i R) x:ZMod M)*(x - g))+
    (∑ x∈E,(ind (f (insert j R)) x:ZMod M)*(x - g) - ∑ x∈E,(ind (insert j R) x:ZMod M)*(x - g)) -
    (∑ x∈E,(ind (f R) x:ZMod M)*(x - g) - ∑ x∈E,(ind R x:ZMod M)*(x - g)):=by
    simp only[vZ,Int.cast_sub,Int.cast_add,Int.cast_one,sub_mul,add_mul,one_mul,
     sum_sub_distrib,sum_add_distrib]
   rw[hexp,sum_sub_distrib,sum_const,nsmul_eq_mul,
    hag _ (hf_sub _ m),hag _ m,hag _ (hf_sub _ n),hag _ n,
    hag _ (hf_sub _ hRE),hag _ hRE]
   have h1:=hf_mark (insert i R) m;have h2:=hf_mark (insert j R) n;have h3:=hf_mark R hRE
   linear_combination h1+h2 - h3
  set dj:ℤ:=(mg R:ℤ) - ((mg (insert i R):ℤ)+(mg (insert j R):ℤ))
  have r:(∑ x∈E,x - (#E:ZMod M)*g) - ∑ x∈E,(mult x:ZMod M)*(x - g)=(dj:ZMod M)*g:=by
   rw[p];dsimp[dj];push_cast;ring
  have s:z15 (15+dj+((#E:ℤ) - ∑ x∈E,(mult x:ℤ)))
   (4+((#E:ℤ) - ∑ x∈E,(mult x:ℤ)))=true:=
   k (rOf R) ((rOf (insert i R)).1+(rOf (insert j R)).1,(rOf (insert i R)).2+(rOf (insert j R)).2) _
    (by rw[q];dsimp[rOf];ring) hTr
  have ⟨heq,hdj0⟩:=z34 hA hg1 hg2 hg4 hg8 hdist Subset.rfl mult dj r s
  have hd_eq:(rOf R).2=(rOf (insert i R)).2+(rOf (insert j R)).2:=by
   have hak: ∑ x∈E,(mult x:ℤ)=(#E:ℤ):=by
    have h1: ∑ x∈E,(mult x:ℤ)= ∑ _∈E,(1:ℤ):=
     sum_congr rfl fun x hx=>by have:=heq x hx;rw[if_pos hx] at this;exact_mod_cast this
    rw[h1,sum_const,nsmul_eq_mul,mul_one]
   rw[q] at hak;dsimp[rOf];omega
  have hm_eq:(rOf R).1=(rOf (insert i R)).1+(rOf (insert j R)).1:=by
   have habs:dj.natAbs< addOrderOf g:=by
    dsimp[dj];omega
   have hnat:(dj.natAbs:ZMod M)*g=0:=by
    by_cases hnn:0≤ dj
    · have h1:=congrArg (Int.cast:ℤ→ ZMod M) (Int.natAbs_of_nonneg hnn)
      have:(dj.natAbs:ZMod M)=(dj:ZMod M):=by simpa using h1
      rw[this];exact hdj0
    · have h1:=congrArg (Int.cast:ℤ→ ZMod M) (Int.ofNat_natAbs_of_nonpos (le_of_not_ge hnn))
      have:(dj.natAbs:ZMod M)=-(dj:ZMod M):=by simpa using h1
      rw[this,neg_mul,hdj0,neg_zero]
   have hdvd:addOrderOf g∣dj.natAbs:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by simpa[nsmul_eq_mul] using hnat)
   have h0:dj.natAbs=0:=Nat.eq_zero_of_dvd_of_lt hdvd habs;dsimp[dj,rOf] at h0 ⊢;omega
  have hao:z1d (rOf R) ((rOf (insert i R)).1+(rOf (insert j R)).1,
   (rOf (insert i R)).2+(rOf (insert j R)).2)=false:=by
   unfold z1d z1c
   rw[show (rOf R).1 - ((rOf (insert i R)).1+(rOf (insert j R)).1)=0 by omega,
    show (rOf R).2 - ((rOf (insert i R)).2+(rOf (insert j R)).2)=0 by omega]
   rfl
  rw[hao] at hne;cases hne
lemma z3a {a b:ℤ×ℤ}
 (ha:a∈z17.map Prod.fst) (hb:b∈z17.map Prod.fst)
 (hne:a≠(13,-1)∨b=(13,-1)):z16 a b=true:=by
 simp only[z17,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at ha hb;rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
 rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
 all_goals first | decide | (exfalso;rcases hne with h | h <;> first | exact h rfl | cases h)
lemma z3b {a b:ℤ×ℤ} (ha:a∈z19) (hb:b∈z19) :
 z16 a b=true:=by
 simp only[z19,List.mem_cons,List.not_mem_nil,or_false] at ha hb;rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
lemma z3c {s a:ℤ×ℤ} (hs:s∈z19) (ha:a∈z17.map Prod.fst) :
 z16 s a=true:=by
 simp only[z19,z17,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hs ha;rcases hs with rfl | rfl <;> rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
lemma z3d {r:ℤ×ℤ} (hw:0< z18 r):r∈z17.map Prod.fst:=by
 simp only[z17,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
 by_contra hn;push Not at hn
 have hz:z18 r=0:=by
  unfold z18
  split <;> rename_i heq
  · exact absurd rfl hn.1
  · exact absurd rfl hn.2.1
  · exact absurd rfl hn.2.2.1
  · exact absurd rfl hn.2.2.2.1
  · exact absurd rfl hn.2.2.2.2.1
  · exact absurd rfl hn.2.2.2.2.2
  · rfl
 omega
lemma z3e (r:ℤ×ℤ):z18 r≤30:=by
 unfold z18;split <;> omega
lemma z3f {a:ℤ×ℤ} {d:ℕ} (ha:a∈z17.map Prod.fst)
 (hd1:1≤ d) (hd4:d≤4) (hnot:¬ (a=(13,-1)∧d=4))
 (h120:a=(12,0)→ d≤3) (h140:a=(14,0)→ d≤3)
 (h150:a=(15,0)→ d≤3) (h151:a=(15,1)→ d≤3) :
 (z18 a:ℚ) / (d:ℚ)=((z18 a / d:ℕ):ℚ):=by
 simp only[z17,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at ha;rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
 · interval_cases d <;> norm_num [z18]
 · have:=h120 rfl;interval_cases d <;> norm_num [z18]
 · have b:d≠4:=fun h=>hnot ⟨rfl,h⟩;interval_cases d <;> first | exact absurd rfl b | norm_num [z18]
 · have:=h140 rfl;interval_cases d <;> norm_num [z18]
 · have:=h150 rfl;interval_cases d <;> norm_num [z18]
 · have:=h151 rfl;interval_cases d <;> norm_num [z18]
lemma z40 {M:ℕ} [NeZero M] {_A E:Finset (ZMod M)}
 {g:ZMod M} (ho25:25≤ addOrderOf g)
 {R:Finset (ZMod M)} {f:Finset (ZMod M)→ Finset (ZMod M)} {mg:Finset (ZMod M)→ℕ}
 (hf_mark:∀ S⊆E,∑ x∈f S,x - (#(f S):ZMod M)*g= ∑ x∈S,x - (#S:ZMod M)*g+(mg S:ZMod M)*g)
 {i j:ZMod M} (hiE:i∈E) (hjE:j∈E) (hiR:i∉R) (hjR:j∉R) (hij:i≠ j)
 (hRE:R⊆E) (hm_i:mg (insert i R)=12) (hd_i:#(f (insert i R))=#(insert i R))
 (hm_j:mg (insert j R)=12) (hd_j:#(f (insert j R))=#(insert j R))
 (hpi:insert i R\f (insert i R)={i}) (hpj:insert j R\f (insert j R)={j})
 (hj_fi:j∈f (insert i R)) (hi_fj:i∈f (insert j R)):False:=by
 have c:∀ a b:ZMod M,a∉R→ b∉R→ a≠ b→
  insert a R\f (insert a R)={a}→ b∈f (insert a R)→
  #(f (insert a R))=#(insert a R)→ f (insert a R)=insert b R:=by
  intro a b haR hbR _ hpa hb_fa hda
  have d:insert b R⊆f (insert a R):=by
   intro x hx;rcases mem_insert.mp hx with rfl | hxR
   · exact hb_fa
   · by_contra hnf;have e:x∈insert a R\f (insert a R):=mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hxR,hnf⟩;rw[hpa,mem_singleton] at e;exact haR (e ▸ hxR)
  have h:#(insert b R)=#(f (insert a R)):=by
   rw[hda,card_insert_of_notMem hbR,card_insert_of_notMem haR]
  exact (eq_of_subset_of_card_le d h.ge).symm
 have k:f (insert i R)=insert j R:=c i j hiR hjR hij hpi hj_fi hd_i;have l:f (insert j R)=insert i R:=c j i hjR hiR hij.symm hpj hi_fj hd_j;have h1:=hf_mark (insert i R) (Finset.insert_subset hiE hRE);have h2:=hf_mark (insert j R) (Finset.insert_subset hjE hRE);rw[k,hm_i,sum_insert hjR,sum_insert hiR,
  card_insert_of_notMem hjR,card_insert_of_notMem hiR] at h1
 rw[l,hm_j,sum_insert hiR,sum_insert hjR,
  card_insert_of_notMem hiR,card_insert_of_notMem hjR] at h2
 have m:(24:ZMod M)*g=0:=by linear_combination -(h1+h2)
 have n:addOrderOf g∣24:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by simpa[nsmul_eq_mul] using m)
 have hpos:=Nat.le_of_dvd (by omega:0<24) n
 omega
lemma z41 {M:ℕ} [NeZero M] {A E:Finset (ZMod M)} (hEA:E⊆A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 {g:ZMod M} {R:Finset (ZMod M)} {f:Finset (ZMod M)→ Finset (ZMod M)} {mg:Finset (ZMod M)→ℕ}
 (hf_mark:∀ S⊆E,∑ x∈f S,x - (#(f S):ZMod M)*g= ∑ x∈S,x - (#S:ZMod M)*g+(mg S:ZMod M)*g)
 {i j k:ZMod M} (hiE:i∈E) (hjE:j∈E) (hkE:k∈E)
 (hiR:i∉R) (hjR:j∉R) (hkR:k∉R) (hij:i≠ j) (hik:i≠ k) (hjk:j≠ k)
 (hRE:R⊆E) (hm_i:mg (insert i R)=12) (hd_i:#(f (insert i R))=#(insert i R))
 (hm_j:mg (insert j R)=12) (hd_j:#(f (insert j R))=#(insert j R))
 (hni_fi:i∉f (insert i R)) (hnj_fj:j∉f (insert j R)) (hnk_fk:k∉f (insert k R))
 (hpi2:#(insert i R\f (insert i R))≤2) (hpj2:#(insert j R\f (insert j R))≤2)
 (hpk2:#(insert k R\f (insert k R))≤2)
 (hj_fi:j∈f (insert i R)) (hk_fi:k∈f (insert i R))
 (hi_fj:i∈f (insert j R)) (hk_fj:k∈f (insert j R))
 (hp4_ij:((insert i R\f (insert i R))∩(insert j R\f (insert j R))∩f R).Nonempty)
 (hp4_ik:((insert i R\f (insert i R))∩(insert k R\f (insert k R))∩f R).Nonempty):False:=by
 classical
 rcases hp4_ij with ⟨x,hx⟩;have c:x∈insert i R\f (insert i R):=(mem_inter.mp (mem_inter.mp hx).1).1;have d:x∈insert j R\f (insert j R):=(mem_inter.mp (mem_inter.mp hx).1).2
 have e:x∈R:=by
  have h1:=(mem_sdiff.mp c).1;have h2:=(mem_sdiff.mp d).1;rcases mem_insert.mp h1 with h | h;· rcases mem_insert.mp h2 with h' | h';exact absurd (h.symm.trans h') hij;exact h'
  · exact h
 have l:x≠ i:=fun h=>hiR (h ▸ e);have m:x≠ j:=fun h=>hjR (h ▸ e)
 have n:insert i R\f (insert i R)={i,x}:=by
  have o:({i,x}:Finset (ZMod M))⊆insert i R\f (insert i R):=by
   intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl
   · exact mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,hni_fi⟩
   · exact c
  exact (eq_of_subset_of_card_le o (by rw[Finset.card_pair l.symm];exact hpi2)).symm
 have p:insert j R\f (insert j R)={j,x}:=by
  have o:({j,x}:Finset (ZMod M))⊆insert j R\f (insert j R):=by
   intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl
   · exact mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,hnj_fj⟩
   · exact d
  exact (eq_of_subset_of_card_le o (by rw[Finset.card_pair m.symm];exact hpj2)).symm
 have _:=hp4_ik;have _:=hnk_fk;have _:=hpk2;have _:=hkE;have q:∀ a b:ZMod M,a∉R→ b∉R→ a≠ b→ a≠ k→ b≠ k→
  insert a R\f (insert a R)={a,x}→ b∈f (insert a R)→ k∈f (insert a R)→
  #(f (insert a R))=#(insert a R)→ f (insert a R)=insert b (insert k (R.erase x)):=by
  intro a b haR hbR _ _ hbk hpa hb_fa hk_fa hda
  have o:insert b (insert k (R.erase x))⊆f (insert a R):=by
   intro z hz;simp only[mem_insert,mem_erase] at hz;rcases hz with rfl | rfl | ⟨hzx,hzR⟩
   · exact hb_fa
   · exact hk_fa
   · by_contra hnf
     have r:z∈insert a R\f (insert a R):=mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hzR,hnf⟩;rw[hpa] at r;simp only[mem_insert,mem_singleton] at r;rcases r with rfl | rfl
     · exact haR hzR
     · exact absurd rfl hzx
  have s:#(insert b (insert k (R.erase x)))=#(f (insert a R)):=by
   rw[hda,card_insert_of_notMem haR,
    card_insert_of_notMem (by simp[hbk,hbR]),
    card_insert_of_notMem (by simp[hkR]),
    card_erase_of_mem e]
   have:=card_pos.mpr ⟨x,e⟩;omega
  exact (eq_of_subset_of_card_le o s.ge).symm
 have t:=q i j hiR hjR hij hik hjk n hj_fi hk_fi hd_i;have u:=q j i hjR hiR hij.symm hjk hik p hi_fj hk_fj hd_j;have v:=hf_mark (insert i R) (Finset.insert_subset hiE hRE);have w:=hf_mark (insert j R) (Finset.insert_subset hjE hRE)
 rw[hd_i,hm_i,t,sum_insert (by simp[hjk,hjR]),sum_insert (by simp[hkR]),
  sum_insert hiR,card_insert_of_notMem hiR] at v
 rw[hd_j,hm_j,u,sum_insert (by simp[hik,hiR]),sum_insert (by simp[hkR]),
  sum_insert hjR,card_insert_of_notMem hjR] at w
 have y:2*i=2*j:=by linear_combination w - v
 exact hij (hinj (hEA hiE) (hEA hjE) y)
lemma z42 {M:ℕ} [NeZero M] {A E:Finset (ZMod M)} (hEA:E⊆A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 {g:ZMod M} {R:Finset (ZMod M)} {f:Finset (ZMod M)→ Finset (ZMod M)} {mg:Finset (ZMod M)→ℕ}
 (hf_mark:∀ S⊆E,∑ x∈f S,x - (#(f S):ZMod M)*g= ∑ x∈S,x - (#S:ZMod M)*g+(mg S:ZMod M)*g)
 {i j k:ZMod M} (hiE:i∈E) (hjE:j∈E) (hkE:k∈E)
 (hiR:i∉R) (hjR:j∉R) (hkR:k∉R) (hij:i≠ j) (hik:i≠ k) (hjk:j≠ k)
 (hRE:R⊆E) (hm_i:mg (insert i R)=15) (hd_i:#(f (insert i R))=#(insert i R)+1)
 (hm_j:mg (insert j R)=15) (hd_j:#(f (insert j R))=#(insert j R)+1)
 (hpi:insert i R\f (insert i R)={i}) (hpj:insert j R\f (insert j R)={j})
 (hj_fi:j∈f (insert i R)) (hk_fi:k∈f (insert i R))
 (hi_fj:i∈f (insert j R)) (hk_fj:k∈f (insert j R)):False:=by
 have _:=hkE;have c:∀ a b:ZMod M,a∉R→ b∉R→ b≠ k→
  insert a R\f (insert a R)={a}→ b∈f (insert a R)→ k∈f (insert a R)→
  #(f (insert a R))=#(insert a R)+1→ f (insert a R)=insert b (insert k R):=by
  intro a b haR hbR hbk hpa hb_fa hk_fa hda
  have d:insert b (insert k R)⊆f (insert a R):=by
   intro z hz;simp only[mem_insert] at hz;rcases hz with rfl | rfl | hzR
   · exact hb_fa
   · exact hk_fa
   · by_contra hnf;have e:z∈insert a R\f (insert a R):=mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hzR,hnf⟩;rw[hpa,mem_singleton] at e;exact haR (e ▸ hzR)
  have h:#(insert b (insert k R))=#(f (insert a R)):=by
   rw[hda,card_insert_of_notMem haR,
    card_insert_of_notMem (by simp[hbk,hbR]),card_insert_of_notMem hkR]
  exact (eq_of_subset_of_card_le d h.ge).symm
 have l:=c i j hiR hjR hjk hpi hj_fi hk_fi hd_i;have m:=c j i hjR hiR hik hpj hi_fj hk_fj hd_j;have h1:=hf_mark (insert i R) (Finset.insert_subset hiE hRE);have h2:=hf_mark (insert j R) (Finset.insert_subset hjE hRE)
 rw[hd_i,hm_i,l,sum_insert (by simp[hjk,hjR]),sum_insert hkR,
  sum_insert hiR,card_insert_of_notMem hiR] at h1
 rw[hd_j,hm_j,m,sum_insert (by simp[hik,hiR]),sum_insert hkR,
  sum_insert hjR,card_insert_of_notMem hjR] at h2
 have n:2*i=2*j:=by linear_combination h2 - h1
 exact hij (hinj (hEA hiE) (hEA hjE) n)
lemma z43 {M:ℕ} [NeZero M] {E R:Finset (ZMod M)}
 {f:Finset (ZMod M)→ Finset (ZMod M)} {mg:Finset (ZMod M)→ℕ}
 {I:Finset (ZMod M)} (_hIE:I⊆E) (hIR:Disjoint I R)
 (_hdel:∀ a∈I,a∉f (insert a R))
 (hp3:∀ a∈I,∀ b∈I,a≠ b→
  z16 ((mg (insert a R):ℤ),(#(f (insert a R)):ℤ) - #(insert a R))
   ((mg (insert b R):ℤ),(#(f (insert b R)):ℤ) - #(insert b R))=true→
  b∈f (insert a R))
 {i:ZMod M} (hi:i∈I) :
 ((#((I.erase i).filter fun j=>
  z16 ((mg (insert i R):ℤ),(#(f (insert i R)):ℤ) - #(insert i R))
   ((mg (insert j R):ℤ),(#(f (insert j R)):ℤ) - #(insert j R))):ℤ) -
  ((#(f (insert i R)):ℤ) - #(insert i R)))≤#(insert i R\f (insert i R)):=by
 classical
 set S:=insert i R
 set J:=(I.erase i).filter fun j=>
  z16 ((mg S:ℤ),(#(f S):ℤ) - #S)
   ((mg (insert j R):ℤ),(#(f (insert j R)):ℤ) - #(insert j R))
 have c:J⊆f S\S:=by
  intro j hj;have d:j∈I:=(mem_erase.mp (mem_filter.mp hj).1).2;have e:j≠ i:=(mem_erase.mp (mem_filter.mp hj).1).1;have hT:z16 _ _ = true:=(mem_filter.mp hj).2;have g:j∈f S:=hp3 i hi j d e.symm hT;have h:j∉R:=disjoint_left.mp hIR d
  exact mem_sdiff.mpr ⟨g,by simp[S,e,h]⟩
 have hle:#J≤#(f S\S):=card_le_card c;have h1:=Finset.card_sdiff_add_card_inter (f S) S;have h2:=Finset.card_sdiff_add_card_inter S (f S);rw[inter_comm] at h2
 have h_diff:(#(f S\S):ℤ) - #(S\f S)=(#(f S):ℤ) - #S:=by omega
 omega
lemma z44 {M:ℕ} [NeZero M] {A E R I:Finset (ZMod M)} (hEA:E⊆A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 {g:ZMod M} {f:Finset (ZMod M)→ Finset (ZMod M)} {mg:Finset (ZMod M)→ℕ}
 (hf_mark:∀ S⊆E,∑ x∈f S,x - (#(f S):ZMod M)*g= ∑ x∈S,x - (#S:ZMod M)*g+(mg S:ZMod M)*g)
 (hRE:R⊆E) (hIE:I⊆E) (hIR:Disjoint I R)
 (hdel:∀ a∈I,a∉f (insert a R))
 (hprim:∀ a∈I,0< z18 ((mg (insert a R):ℤ),(#(f (insert a R)):ℤ) - #(insert a R)))
 (hp3:∀ a∈I,∀ b∈I,a≠ b→
  z16 ((mg (insert a R):ℤ),(#(f (insert a R)):ℤ) - #(insert a R))
   ((mg (insert b R):ℤ),(#(f (insert b R)):ℤ) - #(insert b R))=true→
  b∈f (insert a R)) :
 let rOf:=fun S=>((mg S:ℤ),(#(f S):ℤ) - #S)
 let w:= ∑ i∈I,(z18 (rOf (insert i R)):ℚ) / (#(insert i R\f (insert i R)):ℚ)
 w≤66∧
 (5≤#I→ w≤40)∧
 ((∀ i∈I,rOf (insert i R)=(13,-1))→ w≤6):=by
 classical
 let rOf:=fun S=>((mg S:ℤ),(#(f S):ℤ) - #S)
 have c:∀ i∈I,1≤#(insert i R\f (insert i R)):=fun i hi=>
  card_pos.mpr ⟨i,mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,hdel i hi⟩⟩
 have d:∀ B0:Finset (ZMod M),B0⊆I→(∀ i∈B0,rOf (insert i R)=(13,-1))→
  ∑ i∈B0,(z18 (rOf (insert i R)):ℚ) / (#(insert i R\f (insert i R)):ℚ)≤6:=by
  intro B0 hB0I hB0;by_cases hai:B0=∅;· subst hai;norm_num
  have e:0<#B0:=card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hai)
  have l:∀ i∈B0,(z18 (rOf (insert i R)):ℚ) / (#(insert i R\f (insert i R)):ℚ)≤6 / (#B0:ℚ):=by
   intro i hi;have m:=z43 hIE hIR hdel hp3 (hB0I hi)
   have n:B0.erase i⊆(I.erase i).filter (fun j=>z16 (rOf (insert i R)) (rOf (insert j R))):=by
    intro j hj;have o:=(mem_erase.mp hj).1;have p:=(mem_erase.mp hj).2;refine mem_filter.mpr ⟨mem_erase.mpr ⟨o,hB0I p⟩,?_⟩;rw[hB0 i hi,hB0 j p];decide
   have q:#(B0.erase i)=#B0 - 1:=card_erase_of_mem hi
   have hc:#B0≤#(insert i R\f (insert i R)):=by
    have hlc:=card_le_card n
    have hdi:(#(f (insert i R)):ℤ) - #(insert i R)=-1:=by
     have:=congrArg Prod.snd (hB0 i hi);dsimp[rOf] at this;exact this
    have hBpos:1≤#B0:=e;change _≤ _ at m;have r:(I.erase i).filter (fun j=>z16 ((mg (insert i R):ℤ),(#(f (insert i R)):ℤ) - #(insert i R))
     ((mg (insert j R):ℤ),(#(f (insert j R)):ℤ) - #(insert j R)))=
     (I.erase i).filter (fun j=>z16 (rOf (insert i R)) (rOf (insert j R))):=rfl
    rw[r] at m;omega
   rw[hB0 i hi,show (z18 (13,-1):ℚ)=6 by norm_num [z18]]
   exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hc)
  calc ∑ i∈B0,_≤ ∑ _∈B0,(6 / (#B0:ℚ)):=sum_le_sum l
    _ = (#B0:ℚ)*(6 / (#B0:ℚ)):=by rw[sum_const,nsmul_eq_mul]
    _ = 6:=mul_div_cancel₀ 6 (by exact_mod_cast e.ne')
 have s:∀ i∈I,rOf (insert i R)≠(13,-1)→
  (#I:ℤ) - 1 - (rOf (insert i R)).2≤#(insert i R\f (insert i R)):=by
  intro i hi hne;have m:=z43 hIE hIR hdel hp3 hi
  have n:I.erase i⊆(I.erase i).filter (fun j=>z16 (rOf (insert i R)) (rOf (insert j R))):=by
   intro j hj;have t:=(mem_erase.mp hj).2;exact mem_filter.mpr ⟨hj,z3a (z3d (hprim i hi)) (z3d (hprim j t)) (Or.inl hne)⟩
  have hc:=card_le_card n;have q:#(I.erase i)=#I - 1:=card_erase_of_mem hi;have hIpos:1≤#I:=card_pos.mpr ⟨i,hi⟩;dsimp[rOf] at*;omega
 have u:∀ i∈I,rOf (insert i R)≠(13,-1)→4≤#I→
  (z18 (rOf (insert i R)):ℚ) / (#(insert i R\f (insert i R)):ℚ)≤
   max (30 / ((#I:ℚ) - 1)) (24 / ((#I:ℚ) - 2)):=by
  intro i hi hne h4;have m:=s i hi hne;have v:=z3d (hprim i hi);simp only[z17,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at v
  have hI4Q:(4:ℚ)≤#I:=by exact_mod_cast h4
  have y:(0:ℚ)<(#I:ℚ) - 1:=by linarith
  have hd:(0:ℚ)<(#I:ℚ) - 2:=by linarith
  rcases v with h | h | h | h | h | h
  · have h':rOf (insert i R)=(12,-1):=h
    have hp:(#I:ℚ)≤#(insert i R\f (insert i R)):=by
     rw[h'] at m;dsimp at m;exact_mod_cast (by omega:#I≤#(insert i R\f (insert i R)))
    rw[h'];have h1:(z18 (12,-1):ℚ) / #(insert i R\f (insert i R))≤12 / #I:=
     div_le_div_of_nonneg_left (by norm_num [z18]) (by positivity) hp
    have h2:(12:ℚ) / #I≤30 / ((#I:ℚ) - 1):=by
     rw[div_le_div_iff₀ (by positivity) y];linarith
    exact le_trans (le_trans h1 h2) (le_max_left _ _)
  · have h':rOf (insert i R)=(12,0):=h
    have hp:(#I:ℚ) - 1≤#(insert i R\f (insert i R)):=by
     rw[h'] at m;dsimp at m;have:((#I - 1:ℕ):ℚ)≤#(insert i R\f (insert i R)):=by exact_mod_cast (by omega:#I - 1≤ _)
     rw[Nat.cast_sub (by omega:1≤#I),Nat.cast_one] at this;exact this
    rw[h'];exact le_trans (div_le_div_of_nonneg_left (by norm_num [z18]) y hp) (le_max_left _ _)
  · exact absurd h hne
  · have h':rOf (insert i R)=(14,0):=h
    have hp:(#I:ℚ) - 1≤#(insert i R\f (insert i R)):=by
     rw[h'] at m;dsimp at m;have:((#I - 1:ℕ):ℚ)≤#(insert i R\f (insert i R)):=by exact_mod_cast (by omega:#I - 1≤ _)
     rw[Nat.cast_sub (by omega:1≤#I),Nat.cast_one] at this;exact this
    rw[h']
    have h1:(z18 (14,0):ℚ) / #(insert i R\f (insert i R))≤30 / ((#I:ℚ) - 1):=by
     calc (12:ℚ) / _≤12 / ((#I:ℚ) - 1):=div_le_div_of_nonneg_left (by norm_num) y hp
       _≤30 / ((#I:ℚ) - 1):=div_le_div_of_nonneg_right (by norm_num) y.le
    exact le_trans h1 (le_max_left _ _)
  · have h':rOf (insert i R)=(15,0):=h
    have hp:(#I:ℚ) - 1≤#(insert i R\f (insert i R)):=by
     rw[h'] at m;dsimp at m;have:((#I - 1:ℕ):ℚ)≤#(insert i R\f (insert i R)):=by exact_mod_cast (by omega:#I - 1≤ _)
     rw[Nat.cast_sub (by omega:1≤#I),Nat.cast_one] at this;exact this
    rw[h']
    have h1:(z18 (15,0):ℚ) / #(insert i R\f (insert i R))≤30 / ((#I:ℚ) - 1):=by
     calc (6:ℚ) / _≤6 / ((#I:ℚ) - 1):=div_le_div_of_nonneg_left (by norm_num) y hp
       _≤30 / ((#I:ℚ) - 1):=div_le_div_of_nonneg_right (by norm_num) y.le
    exact le_trans h1 (le_max_left _ _)
  · have h':rOf (insert i R)=(15,1):=h
    have hp:(#I:ℚ) - 2≤#(insert i R\f (insert i R)):=by
     rw[h'] at m;dsimp at m;have:((#I - 2:ℕ):ℚ)≤#(insert i R\f (insert i R)):=by exact_mod_cast (by omega:#I - 2≤ _)
     rw[Nat.cast_sub (by omega:2≤#I)] at this;exact_mod_cast this
    rw[h'];exact le_trans (div_le_div_of_nonneg_left (by norm_num [z18]) hd hp) (le_max_right _ _)
 have he:5≤#I→ ∑ i∈I,(z18 (rOf (insert i R)):ℚ) / (#(insert i R\f (insert i R)):ℚ)≤40:=by
  intro h5
  set B0:=I.filter (fun i=>rOf (insert i R)=(13,-1))
  set N0:=I.filter (fun i=>rOf (insert i R)≠(13,-1))
  have hf: ∑ i∈I,(z18 (rOf (insert i R)):ℚ) / (#(insert i R\f (insert i R)):ℚ)=
   ∑ i∈B0,(z18 (rOf (insert i R)):ℚ) / (#(insert i R\f (insert i R)):ℚ)+
   ∑ i∈N0,(z18 (rOf (insert i R)):ℚ) / (#(insert i R\f (insert i R)):ℚ):=by
   rw[← sum_union (disjoint_left.mpr fun x h1 h2=>(mem_filter.mp (show x∈N0 from h2)).2 (mem_filter.mp (show x∈B0 from h1)).2)];congr 1;ext x;simp only[B0,N0,mem_union,mem_filter];tauto
  have hg:#B0+#N0=#I:=by
   rw[← card_union_of_disjoint (disjoint_left.mpr fun x h1 h2=>(mem_filter.mp (show x∈N0 from h2)).2 (mem_filter.mp (show x∈B0 from h1)).2)];congr 1;ext x;simp only[B0,N0,mem_union,mem_filter];tauto
  have hIQ:(5:ℚ)≤#I:=by exact_mod_cast h5
  have hVk:max (30 / ((#I:ℚ) - 1)) (24 / ((#I:ℚ) - 2))≤8:=by
   refine max_le ?_ ?_
   · rw[div_le_iff₀ (by linarith)];linarith
   · rw[div_le_iff₀ (by linarith)];linarith
  have hkVk:(#I:ℚ)*max (30 / ((#I:ℚ) - 1)) (24 / ((#I:ℚ) - 2))≤40:=by
   by_cases h5':#I=5
   · rw[h5'];norm_num
   · have h6:(6:ℚ)≤#I:=by exact_mod_cast (by omega:6≤#I)
     have hm:max (30 / ((#I:ℚ) - 1)) (24 / ((#I:ℚ) - 2))=30 / ((#I:ℚ) - 1):=
      max_eq_left (by rw[div_le_div_iff₀ (by linarith) (by linarith)];nlinarith)
     rw[hm,mul_div_assoc',div_le_iff₀ (by linarith)];linarith
  have hh: ∑ i∈N0,(z18 (rOf (insert i R)):ℚ) / (#(insert i R\f (insert i R)):ℚ)≤
   (#N0:ℚ)*max (30 / ((#I:ℚ) - 1)) (24 / ((#I:ℚ) - 2)):=by
   calc ∑ i∈N0,_≤ ∑ _∈N0,max (30 / ((#I:ℚ) - 1)) (24 / ((#I:ℚ) - 2)):=
         sum_le_sum fun i hi=>u i (mem_filter.mp hi).1 (mem_filter.mp hi).2 (by omega)
     _ = _:=by rw[sum_const,nsmul_eq_mul]
  rw[hf];by_cases hB0e:#B0=0
  · have:B0=∅:=card_eq_zero.mp hB0e;rw[this,sum_empty,zero_add]
    have hNI:(#N0:ℚ)=#I:=by exact_mod_cast (by omega:#N0=#I)
    rw[hNI] at hh;linarith
  · have hB1:=d B0 (filter_subset _ _) fun i hi=>(mem_filter.mp hi).2
    have hl:(#N0:ℚ)≤(#I:ℚ) - 1:=by
     have h:#N0+1≤#I:=by omega
     have hq:(#N0:ℚ)+1≤#I:=by exact_mod_cast h
     linarith
    have hposV:0≤ max (30 / ((#I:ℚ) - 1)) (24 / ((#I:ℚ) - 2)):=
     le_trans (div_nonneg (by norm_num) (by linarith)) (le_max_left _ _)
    have h6_le:(#N0:ℚ)*max (30 / ((#I:ℚ) - 1)) (24 / ((#I:ℚ) - 2))≤34:=by
     by_cases h5':#I=5
     · rw[h5'] at hl ⊢;norm_num at hl ⊢
       have hNq:(#N0:ℚ)≤4:=by exact_mod_cast hl
       linarith
     · have h6:(6:ℚ)≤#I:=by exact_mod_cast (by omega:6≤#I)
       have hm:max (30 / ((#I:ℚ) - 1)) (24 / ((#I:ℚ) - 2))=30 / ((#I:ℚ) - 1):=
        max_eq_left (by rw[div_le_div_iff₀ (by linarith) (by linarith)];linarith)
       calc (#N0:ℚ)*max _ _≤((#I:ℚ) - 1)*(30 / ((#I:ℚ) - 1)):=by
             rw[hm];exact mul_le_mul_of_nonneg_right hl (div_nonneg (by norm_num) (by linarith))
         _ = 30:=mul_div_cancel₀ 30 (by linarith)
         _≤34:=by norm_num
    linarith
 refine ⟨?_,he,d I Subset.rfl⟩;by_cases h5:5≤#I;· linarith [he h5]
 by_cases h2:#I≤2
 · calc ∑ i∈I,_≤ ∑ _∈I,(30:ℚ):=sum_le_sum fun i hi=>by
         have h1:(z18 (rOf (insert i R)):ℚ)≤30:=by exact_mod_cast z3e _
         have hp:(1:ℚ)≤#(insert i R\f (insert i R)):=by exact_mod_cast c i hi
         exact (div_le_self (by positivity) hp).trans h1
     _ = (#I:ℚ)*30:=by rw[sum_const,nsmul_eq_mul]
     _≤66:=by
         have ho:(#I:ℚ)≤2:=by exact_mod_cast h2
         linarith
 by_cases h4:#I=4
 · set B0:=I.filter (fun i=>rOf (insert i R)=(13,-1))
   set N0:=I.filter (fun i=>rOf (insert i R)≠(13,-1))
   have hf: ∑ i∈I,(z18 (rOf (insert i R)):ℚ) / (#(insert i R\f (insert i R)):ℚ)=
    ∑ i∈B0,(z18 (rOf (insert i R)):ℚ) / (#(insert i R\f (insert i R)):ℚ)+
    ∑ i∈N0,(z18 (rOf (insert i R)):ℚ) / (#(insert i R\f (insert i R)):ℚ):=by
    rw[← sum_union (disjoint_left.mpr fun x h1 h2=>(mem_filter.mp (show x∈N0 from h2)).2 (mem_filter.mp (show x∈B0 from h1)).2)];congr 1;ext x;simp only[B0,N0,mem_union,mem_filter];tauto
   have hV4:max (30 / ((#I:ℚ) - 1)) (24 / ((#I:ℚ) - 2))≤12:=by rw[h4];norm_num
   have hh: ∑ i∈N0,(z18 (rOf (insert i R)):ℚ) / (#(insert i R\f (insert i R)):ℚ)≤(#N0:ℚ)*12:=by
    calc ∑ i∈N0,_≤ ∑ _∈N0,(12:ℚ):=sum_le_sum fun i hi=>
          (u i (mem_filter.mp hi).1 (mem_filter.mp hi).2 (by omega)).trans hV4
      _ = _:=by rw[sum_const,nsmul_eq_mul]
   have hg:#B0+#N0=4:=by
    rw[← h4,← card_union_of_disjoint (disjoint_left.mpr fun x h1 h2=>(mem_filter.mp (show x∈N0 from h2)).2 (mem_filter.mp (show x∈B0 from h1)).2)];congr 1;ext x;simp only[B0,N0,mem_union,mem_filter];tauto
   have hB_le:=d B0 (filter_subset _ _) fun i hi=>(mem_filter.mp hi).2
   rw[hf];have hNq:(#N0:ℚ)≤4:=by exact_mod_cast (by omega:#N0≤4)
   linarith
 ·
  have h3:#I=3:=by omega
  rcases Finset.card_eq_three.mp h3 with ⟨i,j,k,hij,hik,hjk,hIeq⟩
  rw[hIeq,sum_insert (by simp[hij,hik]),sum_insert (by simp[hjk]),sum_singleton]
  have ht:i∈I:=by rw[hIeq];simp
  have t:j∈I:=by rw[hIeq];simp
  have hu:k∈I:=by rw[hIeq];simp
  have hv:∀ a∈I,(rOf (insert a R)=(15,1)→(z18 (rOf (insert a R)):ℚ) / #(insert a R\f (insert a R))≤24)∧
   (rOf (insert a R)≠(15,1)→(z18 (rOf (insert a R)):ℚ) / #(insert a R\f (insert a R))≤15):=by
   intro a ha;refine ⟨fun h=>?_,fun hne=>?_⟩
   · rw[h,show (z18 (15,1):ℚ)=24 by norm_num [z18]]
     exact div_le_self (by norm_num) (by exact_mod_cast c a ha)
   · by_cases hB:rOf (insert a R)=(13,-1)
     · rw[hB,show (z18 (13,-1):ℚ)=6 by norm_num [z18]]
       have:(6:ℚ) / #(insert a R\f (insert a R))≤6:=div_le_self (by norm_num) (by exact_mod_cast c a ha)
       linarith
     · have m:=s a ha hB
       have v:=z3d (hprim a ha);simp only[z17,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at v;rcases v with h | h | h | h | h | h
       · have h':rOf (insert a R)=(12,-1):=h
         have hp:(3:ℚ)≤#(insert a R\f (insert a R)):=by
          rw[h'] at m;dsimp at m;exact_mod_cast (by omega:3≤#(insert a R\f (insert a R)))
         rw[h',show (z18 (12,-1):ℚ)=12 by norm_num [z18]]
         exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp).trans (by norm_num)
       · have h':rOf (insert a R)=(12,0):=h
         have hp:(2:ℚ)≤#(insert a R\f (insert a R)):=by
          rw[h'] at m;dsimp at m;exact_mod_cast (by omega:2≤#(insert a R\f (insert a R)))
         rw[h',show (z18 (12,0):ℚ)=30 by norm_num [z18]]
         exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp).trans (by norm_num)
       · exact absurd h hB
       · have h':rOf (insert a R)=(14,0):=h
         have hp:(2:ℚ)≤#(insert a R\f (insert a R)):=by
          rw[h'] at m;dsimp at m;exact_mod_cast (by omega:2≤#(insert a R\f (insert a R)))
         rw[h',show (z18 (14,0):ℚ)=12 by norm_num [z18]]
         exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp).trans (by norm_num)
       · have h':rOf (insert a R)=(15,0):=h
         have hp:(2:ℚ)≤#(insert a R\f (insert a R)):=by
          rw[h'] at m;dsimp at m;exact_mod_cast (by omega:2≤#(insert a R\f (insert a R)))
         rw[h',show (z18 (15,0):ℚ)=6 by norm_num [z18]]
         exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp).trans (by norm_num)
       · exact absurd h hne
  by_cases hal:rOf (insert i R)=(15,1)∧rOf (insert j R)=(15,1)∧rOf (insert k R)=(15,1)
  · rcases hal with ⟨hiH,hjH,hkH⟩
    have hw:2≤#(insert i R\f (insert i R))∨2≤#(insert j R\f (insert j R))∨2≤#(insert k R\f (insert k R)):=by
     by_contra hno;push Not at hno
     have hx:∀ a∈I,#(insert a R\f (insert a R))=1→ insert a R\f (insert a R)={a}:=fun a ha hc=>by
      rcases card_eq_one.mp hc with ⟨z,hz⟩;have hm:a∈insert a R\f (insert a R):=mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,hdel a ha⟩;rw[hz,mem_singleton] at hm;rw[hz,hm]
     have hpi:=hx i ht (by have:=c i ht;omega)
     have hpj:=hx j t (by have:=c j t;omega)
     have hT:∀ a b,rOf (insert a R)=(15,1)→ rOf (insert b R)=(15,1)→ z16 (rOf (insert a R)) (rOf (insert b R))=true:=by
      intro a b ha hb;rw[ha,hb];decide
     have hci:#(f (insert i R))=#(insert i R)+1:=by
      have hs:=congrArg Prod.snd hiH;dsimp[rOf] at hs;omega
     have hcj:#(f (insert j R))=#(insert j R)+1:=by
      have hs:=congrArg Prod.snd hjH;dsimp[rOf] at hs;omega
     have hmi:mg (insert i R)=15:=by
      have hs:=congrArg Prod.fst hiH;dsimp[rOf] at hs;omega
     have hmj:mg (insert j R)=15:=by
      have hs:=congrArg Prod.fst hjH;dsimp[rOf] at hs;omega
     exact z42 hEA hinj hf_mark (hIE ht) (hIE t) (hIE hu)
      (disjoint_left.mp hIR ht) (disjoint_left.mp hIR t) (disjoint_left.mp hIR hu)
      hij hik hjk hRE hmi hci hmj hcj hpi hpj
      (hp3 i ht j t hij (hT i j hiH hjH)) (hp3 i ht k hu hik (hT i k hiH hkH))
      (hp3 j t i ht hij.symm (hT j i hjH hiH)) (hp3 j t k hu hjk (hT j k hjH hkH))
    have hd2:∀ a,rOf (insert a R)=(15,1)→2≤#(insert a R\f (insert a R))→
     (z18 (rOf (insert a R)):ℚ) / #(insert a R\f (insert a R))≤12:=fun a ha h2=>by
     rw[ha,show (z18 (15,1):ℚ)=24 by norm_num [z18]]
     have ho:(2:ℚ)≤#(insert a R\f (insert a R)):=by exact_mod_cast h2
     calc (24:ℚ) / #(insert a R\f (insert a R))≤24 / 2:=
           div_le_div_of_nonneg_left (by norm_num) (by norm_num) ho
       _ = 12:=by norm_num
    have ti:=(hv i ht).1 hiH;have tj:=(hv j t).1 hjH;have tk:=(hv k hu).1 hkH;rcases hw with h | h | h
    · linarith [hd2 i hiH h]
    · linarith [hd2 j hjH h]
    · linarith [hd2 k hkH h]
  · by_cases hiH:rOf (insert i R)=(15,1)
    · by_cases hjH:rOf (insert j R)=(15,1)
      · have hkH:rOf (insert k R)≠(15,1):=fun h=>hal ⟨hiH,hjH,h⟩;linarith [(hv i ht).1 hiH,(hv j t).1 hjH,(hv k hu).2 hkH]
      · have hkH:(z18 (rOf (insert k R)):ℚ) / #(insert k R\f (insert k R))≤24:=by
         by_cases h:rOf (insert k R)=(15,1)
         · exact (hv k hu).1 h
         · linarith [(hv k hu).2 h]
        linarith [(hv i ht).1 hiH,(hv j t).2 hjH]
    · have hjH:(z18 (rOf (insert j R)):ℚ) / #(insert j R\f (insert j R))≤24:=by
       by_cases h:rOf (insert j R)=(15,1)
       · exact (hv j t).1 h
       · linarith [(hv j t).2 h]
      have hkH:(z18 (rOf (insert k R)):ℚ) / #(insert k R\f (insert k R))≤24:=by
       by_cases h:rOf (insert k R)=(15,1)
       · exact (hv k hu).1 h
       · linarith [(hv k hu).2 h]
      linarith [(hv i ht).2 hiH]
lemma z45 {M:ℕ} [NeZero M] {E R J:Finset (ZMod M)}
 {f:Finset (ZMod M)→ Finset (ZMod M)} {mg:Finset (ZMod M)→ℕ}
 (hJE:J⊆E) (hJR:Disjoint J R)
 (hdel:∀ a∈J,a∉f (insert a R))
 (hsec:∀ a∈J,((mg (insert a R):ℤ),(#(f (insert a R)):ℤ) - #(insert a R))∈z19)
 (hp3:∀ a∈J,∀ b∈J,a≠ b→
  z16 ((mg (insert a R):ℤ),(#(f (insert a R)):ℤ) - #(insert a R))
   ((mg (insert b R):ℤ),(#(f (insert b R)):ℤ) - #(insert b R))=true→
  b∈f (insert a R)) :
 ∑ i∈J,(1:ℚ) / (#(insert i R\f (insert i R)):ℚ)≤5:=by
 classical
 have c:∀ i∈J,(1:ℚ)≤#(insert i R\f (insert i R)):=fun i hi=>by
  exact_mod_cast card_pos.mpr ⟨i,mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,hdel i hi⟩⟩
 by_cases h5:#J≤5
 · calc ∑ i∈J,(1:ℚ) / #(insert i R\f (insert i R))
       ≤ ∑ _∈J,(1:ℚ):=sum_le_sum fun i hi=>div_le_self (by norm_num) (c i hi)
     _ = (#J:ℚ):=by rw[sum_const,nsmul_eq_mul,mul_one]
     _≤5:=by exact_mod_cast h5
 · have h6:6≤#J:=by omega
   have d:∀ i∈J,(1:ℚ) / #(insert i R\f (insert i R))≤1 / ((#J:ℚ) - 4):=by
    intro i hi;have hlb:=z43 hJE hJR hdel hp3 hi;have e:J.erase i⊆(J.erase i).filter (fun j=>
     z16 ((mg (insert i R):ℤ),(#(f (insert i R)):ℤ) - #(insert i R))
      ((mg (insert j R):ℤ),(#(f (insert j R)):ℤ) - #(insert j R))):=by
     intro j hj;exact mem_filter.mpr ⟨hj,z3b (hsec i hi) (hsec j (mem_erase.mp hj).2)⟩
    have hc:=card_le_card e;have hce:#(J.erase i)=#J - 1:=card_erase_of_mem hi
    have hd3:(#(f (insert i R)):ℤ) - #(insert i R)≤3:=by
     have hm:=hsec i hi;simp only[z19,List.mem_cons,List.not_mem_nil,or_false] at hm;rcases hm with h | h <;> (have:=congrArg Prod.snd h;omega)
    have hJ6Q:(6:ℚ)≤#J:=by exact_mod_cast h6
    have g:(0:ℚ)<(#J:ℚ) - 4:=by linarith
    have k:(#J:ℚ) - 4≤#(insert i R\f (insert i R)):=by
     have l:#J - 4≤#(insert i R\f (insert i R)):=by omega
     have hq:((#J - 4:ℕ):ℚ)≤#(insert i R\f (insert i R)):=by exact_mod_cast l
     rw[Nat.cast_sub (by omega:4≤#J)] at hq;simpa using hq
    exact div_le_div_of_nonneg_left (by norm_num) g k
   calc ∑ i∈J,_≤ ∑ _∈J,(1 / ((#J:ℚ) - 4)):=sum_le_sum d
     _ = (#J:ℚ) / ((#J:ℚ) - 4):=by rw[sum_const,nsmul_eq_mul,mul_one_div]
     _≤5:=by
         have:(6:ℚ)≤#J:=by exact_mod_cast h6
         rw[div_le_iff₀ (by linarith)];linarith
lemma z46 {α:Type*} [DecidableEq α] :
 ∀ {xs:List α} {k:ℕ} {ms:List α},ms.length=k→
  (∀ x∈ms,x∈xs)→
  (∀ i j,(hij:i< j)→(hj:j< ms.length)→ xs.idxOf (ms[i]' (lt_trans hij hj))≤ xs.idxOf (ms[j]'hj))→
  ms∈z1a k xs
 | _,0,[],_,_,_ => by simp[z1a]
 | [],_+1,_ :: _,_,hmem,_ => by have:=hmem _ (List.mem_cons_self ..);simp at this
 | x :: xs,k+1,m :: ms,hlen,hmem,hord=>by
  simp only[z1a,List.mem_append,List.mem_map];by_cases d:m=x
  · left;refine ⟨ms,z46 (by simpa using hlen) ?_ ?_,by simp[d]⟩
    · intro y hy;exact hmem y (by simp[hy])
    · intro i j hij hj
      exact hord (i+1) (j+1) (by omega) (by simpa using hj)
  · right
    have a:∀ y∈m :: ms,y≠ x:=by
     intro y hy hyx;rcases List.mem_iff_getElem.mp hy with ⟨idx,hidx,hyeq⟩
     have h0:(x :: xs).idxOf ((m :: ms)[0]' (by simp))≤(x :: xs).idxOf ((m :: ms)[idx]'hidx):=by
      by_cases hz:idx=0;· subst hz;exact le_rfl
      · exact hord 0 idx (by omega) hidx
     rw[hyeq,hyx,List.idxOf_cons_self] at h0
     have b:(x :: xs).idxOf m=0:=by simpa using h0
     rw[List.idxOf_cons_ne xs (Ne.symm d)] at b;omega
    refine z46 hlen ?_ ?_
    · intro y hy
      have:=hmem y hy;simp only[List.mem_cons] at this
      exact this.resolve_left (a y hy)
    · intro i j hij hj
      have h1:=hord i j hij hj;have hi:=a _ (List.getElem_mem (lt_trans hij hj));have c:=a _ (List.getElem_mem hj);rw[List.idxOf_cons_ne xs (Ne.symm hi),
       List.idxOf_cons_ne xs (Ne.symm c)] at h1
      omega
lemma z47 :
 ((List.range 33).all fun mi=>
  let m:ℤ:=12+mi
  (List.range 17).all fun di=>
   let d:ℤ:=(di:ℤ) - 10
   let c:ℤ:=m - 16 - 2*d
   if p1B (m,d) && decide (c<11) && !z16 (13,-1) (m,d) &&
    (!z16 (12,-1) (m,d) || !z16 (14,0) (m,d) || !z16 (15,0) (m,d))
   then z1b 36 (6*c+(z18 (m,d):ℤ))
   else true)=true:=by cbv
lemma z48 {m d:ℤ} (hp1:p1B (m,d)=true) (hc:m - 16 - 2*d<11)
 (hB:z16 (13,-1) (m,d)=false)
 (hmix:z16 (12,-1) (m,d)=false∨z16 (14,0) (m,d)=false∨z16 (15,0) (m,d)=false) :
 36≤6*(m - 16 - 2*d)+(z18 (m,d):ℤ):=by
 have hm12:12≤ m:=by
  simp only[p1B,Bool.and_eq_true] at hp1;have h:=hp1.1.1.1;cases m with | negSucc _ => simp at h | ofNat mn=>simp only[Nat.ble_eq] at h;change (12:ℤ)≤ mn;omega
 have h7d:7*d< m:=by
  simp only[p1B,Bool.and_eq_true] at hp1;have h:=hp1.1.1.2;cases hs:m - 7*d with | negSucc _ => rw[hs] at h;simp at h | ofNat k=>
   rw[hs] at h;simp only[Nat.blt_eq] at h;have hk:(k:ℤ)=m - 7*d:=hs.symm;omega
 have hm_hi:m<45:=by omega
 have hd_lo:-10≤ d:=by omega
 have hd_hi:d≤6:=by omega
 have h1:=List.all_eq_true.mp z47 (m - 12).toNat (List.mem_range.mpr (by omega))
 have h2:=List.all_eq_true.mp h1 (d+10).toNat (List.mem_range.mpr (by omega))
 dsimp only at h2
 rw[show (12+((m - 12).toNat:ℤ))=m by omega,
  show (((d+10).toNat:ℤ) - 10)=d by omega] at h2
 have a:(p1B (m,d) && decide (m - 16 - 2*d<11) && !z16 (13,-1) (m,d) &&
  (!z16 (12,-1) (m,d) || !z16 (14,0) (m,d) || !z16 (15,0) (m,d)))=true:=by
  simp only[hp1,hc,hB,decide_true,Bool.not_false,Bool.true_and,Bool.or_eq_true];rcases hmix with h | h | h <;> simp[h]
 rw[a,if_pos rfl] at h2;unfold z1b at h2;cases hs:6*(m - 16 - 2*d)+(z18 (m,d):ℤ) - 36 with
 | negSucc _ => rw[hs] at h2;simp at h2
 | ofNat k=>have:(k:ℤ)=6*(m - 16 - 2*d)+(z18 (m,d):ℤ) - 36:=hs.symm;omega
lemma z49 {a b:ℤ}:z1b a b=true↔a≤ b:=by
 unfold z1b;cases h:b - a with
 | negSucc k=>simp;have:b - a=Int.negSucc k:=h;omega
 | ofNat k=>simp;have:b - a=(k:ℤ):=h;omega
lemma pairNeB_of_ne {a b:ℤ×ℤ} (h:a≠ b):z1d a b=true:=by
 unfold z1d z1c;cases hf1:a.1 - b.1 with
 | negSucc _ => simp
 | ofNat n=>
  cases n with
  | zero=>
   cases hf2:a.2 - b.2 with
   | negSucc _ => simp
   | ofNat m=>
    cases m with
    | zero=>
     exfalso;exact h (Prod.ext (by have:a.1 - b.1=0:=hf1;omega)
      (by have:a.2 - b.2=0:=hf2;omega))
    | succ m=>change (!((true) && (match Int.ofNat (m+1) with | Int.ofNat 0=>true | _ => false)))=true;rfl
  | succ n=>change (!((match Int.ofNat (n+1) with | Int.ofNat 0=>true | _ => false) && _))=true;rfl
lemma z4a {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 {g:ZMod M} (hg1:g∈A) (hg2:2*g∈A) (hg4:4*g∈A) (hg8:8*g∈A)
 (h16:16*g∉A) (h16_0:16*g≠0)
 (hdist:g≠2*g∧g≠4*g∧g≠8*g∧2*g≠4*g∧2*g≠8*g∧4*g≠8*g)
 (ho25:25≤ addOrderOf g)
 {f:Finset (ZMod M)→ Finset (ZMod M)} {mg:Finset (ZMod M)→ℕ}
 (hf_sub:∀ S⊆A\({g,2*g,4*g,8*g}:Finset (ZMod M)),f S⊆A\({g,2*g,4*g,8*g}:Finset (ZMod M)))
 (hf_mark:∀ S⊆A\({g,2*g,4*g,8*g}:Finset (ZMod M)),
  ∑ x∈f S,x - (#(f S):ZMod M)*g= ∑ x∈S,x - (#S:ZMod M)*g+(mg S:ZMod M)*g)
 (hp1_all:∀ S⊆A\({g,2*g,4*g,8*g}:Finset (ZMod M)),
  p1B ((mg S:ℤ),(#(f S):ℤ) - #S)=true)
 {R:Finset (ZMod M)} (hRE:R⊆A\({g,2*g,4*g,8*g}:Finset (ZMod M))) :
 let E:=A\({g,2*g,4*g,8*g}:Finset (ZMod M))
 let rOf:=fun S=>((mg S:ℤ),(#(f S):ℤ) - #S)
 let I:=(E\R).filter fun i=>0< z18 (rOf (insert i R))∧i∉f (insert i R)
 let J:=(E\R).filter fun i=>rOf (insert i R)∈z19∧i∉f (insert i R)
 (∑ i∈I,(z18 (rOf (insert i R)):ℚ) / (#(insert i R\f (insert i R)):ℚ))+
 6*(∑ i∈J,(1:ℚ) / (#(insert i R\f (insert i R)):ℚ))≤
 6*((rOf R).1 - 16 - 2*(rOf R).2:ℚ)+(z18 (rOf R):ℚ)+
 (if rOf R∈z19∧(R\f R).Nonempty then 6 else 0):=by
 classical
 set E:=A\({g,2*g,4*g,8*g}:Finset (ZMod M))
 let rOf:=fun S=>((mg S:ℤ),(#(f S):ℤ) - #S)
 set r:=rOf R
 set c:ℤ:=r.1 - 16 - 2*r.2
 set I:=(E\R).filter fun i=>0< z18 (rOf (insert i R))∧i∉f (insert i R)
 set J:=(E\R).filter fun i=>rOf (insert i R)∈z19∧i∉f (insert i R)
 have e:E⊆A:=sdiff_subset;have ⟨_,hp2,hp3,hp4⟩:=z39 hA hg1 hg2 hg4 hg8 h16 h16_0 hdist ho25 hRE hf_sub mg hf_mark;have o:I⊆E:=fun i hi=>(mem_sdiff.mp (mem_filter.mp hi).1).1;have p:Disjoint I R:=disjoint_left.mpr fun i hi=>(mem_sdiff.mp (mem_filter.mp hi).1).2;have q:∀ i∈I,i∉f (insert i R):=fun i hi=>(mem_filter.mp hi).2.2;have w:∀ i∈I,0< z18 (rOf (insert i R)):=fun i hi=>(mem_filter.mp hi).2.1;have hg:∀ a∈I,∀ b∈I,a≠ b→ z16 (rOf (insert a R)) (rOf (insert b R))=true→ b∈f (insert a R):=
  fun a ha b hb hab hT=>hp3 a (o ha) b (o hb) (disjoint_left.mp p ha) (disjoint_left.mp p hb) hab (q a ha) (q b hb) hT
 have hh:J⊆E:=fun i hi=>(mem_sdiff.mp (mem_filter.mp hi).1).1;have hl:Disjoint J R:=disjoint_left.mpr fun i hi=>(mem_sdiff.mp (mem_filter.mp hi).1).2;have hn:∀ i∈J,i∉f (insert i R):=fun i hi=>(mem_filter.mp hi).2.2;have ho:∀ i∈J,rOf (insert i R)∈z19:=fun i hi=>(mem_filter.mp hi).2.1;have hr:∀ a∈J,∀ b∈J,a≠ b→ z16 (rOf (insert a R)) (rOf (insert b R))=true→ b∈f (insert a R):=
  fun a ha b hb hab hT=>hp3 a (hh ha) b (hh hb) (disjoint_left.mp hl ha) (disjoint_left.mp hl hb) hab (hn a ha) (hn b hb) hT
 have ⟨hI66,hI40,hIB6⟩:=z44 e hinj hf_mark hRE o p q w hg;have hJ5:=z45 hh hl hn ho hr
 have hbonus_nn:(0:ℚ)≤ if r∈z19∧(R\f R).Nonempty then 6 else 0:=by split_ifs <;> norm_num
 have hpw_nn:(0:ℚ)≤(z18 r:ℚ):=by positivity
 by_cases hgd:16≤ c
 · have hcQ:(16:ℚ)≤(r.1 - 16 - 2*r.2:ℚ):=by
    have:(16:ℤ)≤ r.1 - 16 - 2*r.2:=hgd;exact_mod_cast this
   linarith
 have hy:p1B r=true:=hp1_all R hRE
 have haa:z1f r=true:=z33 (m:=r.1) (d:=r.2) hy (by dsimp[c] at hgd;omega)
 unfold z1f at haa
 have hac:z19.all (fun s=>z16 s r)=true:=by
  by_contra hf;rw[Bool.not_eq_true] at hf
  change (if r.1 - 16 - 2*r.2≥16 then true else if !z19.all (fun s=>z16 s r) then false else _)=true at haa
  rw[if_neg (by dsimp[c] at hgd;omega),hf] at haa;cases haa
 have had:J=∅:=by
  refine eq_empty_iff_forall_notMem.mpr fun i hi=>?_;have hT:z16 (rOf (insert i R)) r=true:=List.all_eq_true.mp hac _ (ho i hi);have hF:=(hp2 i (hh hi) (disjoint_left.mp hl hi) (hn i hi)).1;rw[hF] at hT;cases hT
 dsimp only;rw[show ((E\R).filter fun i=>rOf (insert i R)∈z19∧i∉f (insert i R))=J from rfl,
  had,sum_empty,mul_zero,add_zero]
 by_cases hgf:11≤ c
 · have hcQ:(11:ℚ)≤(r.1 - 16 - 2*r.2:ℚ):=by exact_mod_cast hgf
   linarith
 have hae:(6*c+(z18 r:ℤ):ℚ)=6*((r.1 - 16 - 2*r.2:ℚ))+(z18 r:ℚ):=by
  dsimp[c];push_cast;ring
 have haf:(let cw:ℤ:=6*c+(z18 r:ℤ)
  if cw<0 then false else
  let allowed:=(z17.map Prod.fst).filter (fun a=>!z16 a r)
  if allowed.isEmpty then true else
  z1b (((if allowed== [(13,-1)] then 6 else 40) - (if z19.contains r then 6 else 0):ℕ):ℤ) cw &&
  [1,2,3,4].all fun k=>(z1a k allowed).all fun ms=>z1b (z1e r ms:ℤ) cw)=true:=by
  have h2:¬ (r.1 - 16 - 2*r.2≥16):=by dsimp[c] at hgd;omega
  have h3:¬ (r.1 - 16 - 2*r.2≥11):=by dsimp[c] at hgf;omega
  rw[if_neg h2] at haa;dsimp only at haa;rw[hac] at haa;simp only[Bool.not_true,Bool.false_eq_true,↓reduceIte] at haa;rw[if_neg h3] at haa;exact haa
 dsimp only at haf
 have hag:0≤6*c+(z18 r:ℤ):=by
  by_contra hlt;rw[if_pos (by omega)] at haf;cases haf
 rw[if_neg (by omega)] at haf
 set allowed:=(z17.map Prod.fst).filter (fun a=>!z16 a r)
 have hah:∀ i∈I,rOf (insert i R)∈allowed:=fun i hi=>by
  refine List.mem_filter.mpr ⟨z3d (w i hi),?_⟩;have hF:=(hp2 i (o hi) (disjoint_left.mp p hi) (q i hi)).1;change (!z16 (rOf (insert i R)) (rOf R))=true;change z16 (rOf (insert i R)) (rOf R)=false at hF;rw[hF];rfl
 by_cases hgg:I=∅
 · rw[show ((E\R).filter fun i=>0< z18 (rOf (insert i R))∧i∉f (insert i R))=I from rfl,hgg,sum_empty]
   have hai:(0:ℚ)≤6*((r.1 - 16 - 2*r.2:ℚ))+(z18 r:ℚ):=by
    rw[← hae];exact_mod_cast hag
   linarith
 have haj:I.Nonempty:=Finset.nonempty_iff_ne_empty.mpr hgg
 have hak:allowed.isEmpty=false:=by
  rcases haj with ⟨i0,hi0⟩;cases he:allowed.isEmpty
  · rfl
  · have:=List.isEmpty_iff.mp he;rw[this] at hah;cases hah i0 hi0
 rw[hak] at haf;simp only[Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at haf;have ⟨hok5,hok14⟩:=haf
 have hal:∀ (hgm:r∈z19),(r.2+1:ℤ)≤(#I:ℤ)→(R\f R).Nonempty:=by
  intro hgm hkd
  have ham:I⊆f R\R:=by
   intro i hi;have hT:z16 r (rOf (insert i R))=true:=z3c hgm (z3d (w i hi));have han:=(hp2 i (o hi) (disjoint_left.mp p hi) (q i hi)).2 hT;exact mem_sdiff.mpr ⟨han,disjoint_left.mp p hi⟩
  have hle:#I≤#(f R\R):=card_le_card ham;have h1:=Finset.card_sdiff_add_card_inter (f R) R;have h2:=Finset.card_sdiff_add_card_inter R (f R);rw[inter_comm] at h2
  have hap:0<#(R\f R):=by dsimp[r,rOf] at hkd;omega
  exact card_pos.mp hap
 have haq:((if allowed== [(13,-1)] then 6 else 40) - (if z19.contains r then 6 else 0):ℕ)≤
  6*c+(z18 r:ℤ):=z49.mp hok5
 by_cases hI5:5≤#I
 · have har:(if r∈z19∧(R\f R).Nonempty then (6:ℚ) else 0)=
    (if z19.contains r then 6 else 0):=by
    by_cases hs:r∈z19
    · have hd3:r.2≤3:=by
       simp only[z19,List.mem_cons,List.not_mem_nil,or_false] at hs;rcases hs with h | h <;> (rw[h];try decide)
      have hne:=hal hs (by omega)
      simp[hs,hne,List.contains_eq_mem]
    · simp[hs,List.contains_eq_mem]
   rw[har];by_cases hgi:allowed== [(13,-1)]
   · have hau:allowed=[(13,-1)]:=beq_iff_eq.mp hgi
     have hB6:=hIB6 fun i hi=>by have:=hah i hi;rw[hau] at this;exact List.mem_singleton.mp this
     have haw:r∉z19:=by
      intro hs
      have h1:(12,-1)∈allowed:=List.mem_filter.mpr ⟨by simp[z17],by
       simp only[z19,List.mem_cons,List.not_mem_nil,or_false] at hs;rcases hs with h | h <;> (rw[h];decide)⟩
      rw[hau] at h1;simp at h1
     rw[hgi] at haq;simp[haw,List.contains_eq_mem] at haq;have hbon0:(if r∈z19∧(R\f R).Nonempty then (6:ℚ) else 0)=0:=if_neg (fun h=>haw h.1)
     have h6q:(6:ℚ)≤6*((r.1 - 16 - 2*r.2:ℚ))+(z18 r:ℚ):=by
      rw[← hae];exact_mod_cast haq
     linarith [hB6,h6q]
   · simp only[hgi,Bool.false_eq_true,↓reduceIte] at haq
     have h40Q:(40:ℚ)≤6*((r.1 - 16 - 2*r.2:ℚ))+(z18 r:ℚ)+(if z19.contains r then 6 else 0):=by
      rw[← hae];by_cases hs:z19.contains r
      · simp only[hs,↓reduceIte] at haq ⊢
        have:(40:ℤ)≤6*c+(z18 r:ℤ)+6:=by omega
        have hq:(40:ℚ)≤((6*c+(z18 r:ℤ):ℤ):ℚ)+6:=by exact_mod_cast this
        push_cast at hq ⊢;linarith
      · simp only[hs,Bool.false_eq_true,↓reduceIte] at haq ⊢
        have:(40:ℤ)≤6*c+(z18 r:ℤ):=by omega
        have hq:(40:ℚ)≤((6*c+(z18 r:ℤ):ℤ):ℚ):=by exact_mod_cast this
        push_cast at hq ⊢;linarith
     exact le_trans (hI40 hI5) h40Q
 have hI1:1≤#I:=card_pos.mpr haj
 have hI4:#I≤4:=by omega
 have hbb:(13,-1)∈allowed→6≤6*c+(z18 r:ℤ):=fun hbd=>by
  have h1:=List.all_eq_true.mp (List.all_eq_true.mp hok14 1 (by simp)) [(13,-1)] (by
   exact z46 (by simp) (by simpa using hbd) (by intro i j hij hj;simp at hj;omega))
  have hle:=z49.mp h1;by_cases hs:r∈z19
  · simp only[z19,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with h | h <;> (dsimp[c];rw[h];decide)
  · have hmb:z1e r [(13,-1)]=6:=by
     unfold z1e;simp[z18,List.contains_eq_mem,hs]
    rw[hmb] at hle;exact hle
 by_cases hgj:∀ i∈I,rOf (insert i R)=(13,-1)
 · rcases haj with ⟨i0,hi0⟩
   have hbd:(13,-1)∈allowed:=by have:=hah i0 hi0;rwa [hgj i0 hi0] at this
   have h6le:(6:ℚ)≤6*((r.1 - 16 - 2*r.2:ℚ))+(z18 r:ℚ):=by
    rw[← hae];exact_mod_cast hbb hbd
   linarith [hIB6 hgj]
 push Not at hgj
 by_cases hgk:#I=4∧(∃ i∈I,rOf (insert i R)=(13,-1))∧
  (∀ i∈I,rOf (insert i R)∈([(12,-1),(13,-1),(14,0),(15,0)]:List (ℤ×ℤ)))
 · rcases hgk with ⟨hdl,⟨ib,hib,hB⟩,hall4⟩
   rcases hgj with ⟨im,him,hneB⟩
   have hB_f:z16 (13,-1) r=false:=by
    have:=(List.mem_filter.mp (hB ▸ hah ib hib)).2;simpa using this
   have hbf:z16 (12,-1) r=false∨z16 (14,0) r=false∨z16 (15,0) r=false:=by
    have h1:=hall4 im him;have h2:=(List.mem_filter.mp (hah im him)).2;simp only[List.mem_cons,List.not_mem_nil,or_false] at h1;rcases h1 with h | h | h | h
    · left;rw[h] at h2;simpa using h2
    · exact absurd h hneB
    · right;left;rw[h] at h2;simpa using h2
    · right;right;rw[h] at h2;simpa using h2
   have hcw36:(36:ℚ)≤6*((r.1 - 16 - 2*r.2:ℚ))+(z18 r:ℚ):=by
    rw[← hae];exact_mod_cast z48 (m:=r.1) (d:=r.2) hy (by dsimp[c] at hgf;omega) hB_f hbf
   have hbg:∀ i∈I,(z18 (rOf (insert i R)):ℚ) / (#(insert i R\f (insert i R)):ℚ)≤9:=by
    intro i hi
    have hap:(1:ℚ)≤#(insert i R\f (insert i R)):=by
     exact_mod_cast card_pos.mpr ⟨i,mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,q i hi⟩⟩
    have hm:=hall4 i hi;simp only[List.mem_cons,List.not_mem_nil,or_false] at hm;rcases hm with h | h | h | h
    · have hlb:=z43 o p q hg hi
      have hbi:I.erase i⊆(I.erase i).filter (fun j=>z16 (rOf (insert i R)) (rOf (insert j R))):=by
       intro j hj;exact mem_filter.mpr ⟨hj,z3a (z3d (w i hi)) (z3d (w j (mem_erase.mp hj).2)) (Or.inl (by rw[h];decide))⟩
      have hc:=card_le_card hbi
      have hce:#(I.erase i)=3:=by rw[card_erase_of_mem hi,hdl]
      have hp:(4:ℚ)≤#(insert i R\f (insert i R)):=by
       change (#({j∈I.erase i | z16 (rOf (insert i R)) (rOf (insert j R))=true}):ℤ) - (rOf (insert i R)).2≤ _ at hlb
       rw[h] at hc hlb;dsimp at hlb;exact_mod_cast (by omega:4≤#(insert i R\f (insert i R)))
      rw[h,show (z18 (12,-1):ℚ)=12 by norm_num [z18]]
      exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp).trans (by norm_num)
    · rw[h,show (z18 (13,-1):ℚ)=6 by norm_num [z18]]
      exact (div_le_self (by norm_num) hap).trans (by norm_num)
    · have hlb:=z43 o p q hg hi
      have hbi:I.erase i⊆(I.erase i).filter (fun j=>z16 (rOf (insert i R)) (rOf (insert j R))):=by
       intro j hj;exact mem_filter.mpr ⟨hj,z3a (z3d (w i hi)) (z3d (w j (mem_erase.mp hj).2)) (Or.inl (by rw[h];decide))⟩
      have hc:=card_le_card hbi
      have hce:#(I.erase i)=3:=by rw[card_erase_of_mem hi,hdl]
      have hp:(3:ℚ)≤#(insert i R\f (insert i R)):=by
       change (#({j∈I.erase i | z16 (rOf (insert i R)) (rOf (insert j R))=true}):ℤ) - (rOf (insert i R)).2≤ _ at hlb
       rw[h] at hc hlb;dsimp at hlb;exact_mod_cast (by omega:3≤#(insert i R\f (insert i R)))
      rw[h,show (z18 (14,0):ℚ)=12 by norm_num [z18]]
      exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp).trans (by norm_num)
    · rw[h,show (z18 (15,0):ℚ)=6 by norm_num [z18]]
      exact (div_le_self (by norm_num) hap).trans (by norm_num)
   calc ∑ i∈I,_≤ ∑ _∈I,(9:ℚ):=sum_le_sum hbg
     _ = (#I:ℚ)*9:=by rw[sum_const,nsmul_eq_mul]
     _ = 36:=by rw[hdl];norm_num
     _≤ _:=by linarith
 let is:List (ZMod M):=I.toList.mergeSort (fun a b=>decide (allowed.idxOf (rOf (insert a R))≤ allowed.idxOf (rOf (insert b R))))
 have hbk:is.Perm I.toList:=List.mergeSort_perm _ _
 have hbl:is.length=#I:=by rw[hbk.length_eq,Finset.length_toList]
 have hbm:is.Nodup:=hbk.nodup_iff.mpr (Finset.nodup_toList I)
 have hbo:∀ x,x∈is↔x∈I:=fun x=>by rw[hbk.mem_iff,Finset.mem_toList]
 have hbp:is.Pairwise (fun a b=>allowed.idxOf (rOf (insert a R))≤ allowed.idxOf (rOf (insert b R))):=by
  have hp:=List.pairwise_mergeSort (le:=fun a b=>decide (allowed.idxOf (rOf (insert a R))≤ allowed.idxOf (rOf (insert b R))))
   (fun a b c h1 h2=>by simp only[decide_eq_true_eq] at h1 h2 ⊢;exact le_trans h1 h2)
   (fun a b=>by simp only[Bool.or_eq_true,decide_eq_true_eq];exact le_total _ _) I.toList
  exact hp.imp fun h=>decide_eq_true_eq.mp h
 let ms:List (ℤ×ℤ):=is.map (fun i=>rOf (insert i R))
 have hbq:ms.length=#I:=by simp[ms,hbl]
 have hbr:ms∈z1a #I allowed:=
  z46 hbq
   (fun a ha=>by rcases List.mem_map.mp ha with ⟨i,hi,rfl⟩;exact hah i ((hbo i).mp hi))
   (fun a b hab hb=>by
    simp only[ms,List.length_map] at hb;simp only[ms,List.getElem_map];have hpw:=List.pairwise_iff_getElem.mp hbp a b (lt_trans hab hb) hb hab;have hbt:∀ (x y:ℤ×ℤ),@BEq.beq _ instBEqOfDecidableEq x y=@BEq.beq _ instBEqProd x y:=
     fun x y=>Bool.eq_iff_iff.mpr (by simp[Prod.ext_iff])
    have hbu:∀ (u:ℤ×ℤ) (l:List (ℤ×ℤ)),
     @List.idxOf (ℤ×ℤ) instBEqOfDecidableEq u l=@List.idxOf (ℤ×ℤ) instBEqProd u l:=fun u l=>by
     induction l with
     | nil=>rfl
     | cons hd tl ih=>simp only[List.idxOf_cons,hbt,ih]
    rw[hbu,hbu];exact hpw)
 have hbv:(z1e r ms:ℤ)≤6*c+(z18 r:ℤ):=
  z49.mp (List.all_eq_true.mp (List.all_eq_true.mp hok14 #I (by
   simp only[List.mem_cons,List.not_mem_nil,or_false];omega)) ms hbr)
 let n:=ms.length
 let idxs:=List.range n
 let cntFn:ℕ→ℤ×ℤ→ℕ:=fun a x=>
  idxs.foldl (fun acc b=>if b != a && z16 x (ms.getD b (0,0)) then acc+1 else acc) 0
 let baseLbs:List ℕ:=idxs.map fun a=>
  let x:=ms.getD a (0,0)
  let cnt:=cntFn a x
  let need:ℤ:=(cnt:ℤ) - x.2
  if need<1 then 1 else need.toNat
 let lbs:List ℕ:=idxs.map fun a=>
  let x:=ms.getD a (0,0)
  let hit:=idxs.any fun b=>
   let y:=ms.getD b (0,0)
   let xy:=(x.1+y.1,x.2+y.2)
   b != a && z16 x y && z16 y x && z16 r xy && z1d r xy
  let b0:=baseLbs.getD a 1
  if hit && b0<2 then 2 else b0
 have hbw:∀ a (ha:a< n),ms.getD a (0,0)=rOf (insert (is[a]' (by simpa[n,ms] using ha)) R):=fun a ha=>by
  have:a< ms.length:=ha
  rw[List.getD_eq_getElem _ _ this];simp[ms]
 have hbx:∀ (a:ℕ) (x:ℤ×ℤ),
  cntFn a x=(idxs.filter fun b=>b != a && z16 x (ms.getD b (0,0))).length:=fun a x=>by
  dsimp only[cntFn];have haux:∀ (xs:List ℕ) (acc:ℕ),
   xs.foldl (fun ac b=>if b != a && z16 x (ms.getD b (0,0)) then ac+1 else ac) acc=
   acc+(xs.filter fun b=>b != a && z16 x (ms.getD b (0,0))).length:=fun xs=>by
   induction xs with
   | nil=>intro acc;simp
   | cons hd tl ih=>
    intro acc;simp only[List.foldl_cons,List.filter_cons];by_cases h:(hd != a && z16 x (ms.getD hd (0,0)))=true
    · simp only[h,↓reduceIte,List.length_cons];rw[ih];omega
    · simp only[h,Bool.false_eq_true,↓reduceIte];rw[ih]
  rw[haux,zero_add]
 have hbz:∀ a (ha:a< n),baseLbs.getD a 1≤#(insert (is[a]' (by simpa[n,ms] using ha)) R\f (insert (is[a]' (by simpa[n,ms] using ha)) R)):=by
  intro a ha
  have ha':a< is.length:=by simpa[n,ms] using ha
  have hiI:is[a]'ha' ∈I:=(hbo _).mp (List.getElem_mem ha');have hcc:1≤#(insert (is[a]'ha') R\f (insert (is[a]'ha') R)):=
   card_pos.mpr ⟨_,mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,q _ hiI⟩⟩
  have hcd:baseLbs.getD a 1=
   (let x:=ms.getD a (0,0)
    let cnt:=cntFn a x
    let need:ℤ:=(cnt:ℤ) - x.2
    if need<1 then 1 else need.toNat):=by
   rw[List.getD_eq_getElem _ _ (by simp[baseLbs,idxs,ha])];simp[baseLbs,idxs]
  rw[hcd,hbw a ha];dsimp only;rw[hbx]
  set x:=is[a]'ha'
  set flt:=idxs.filter fun b=>b != a && z16 (rOf (insert x R)) (ms.getD b (0,0))
  have hflt_card:flt.length≤#((I.erase x).filter fun j=>z16 (rOf (insert x R)) (rOf (insert j R))):=by
   have hcf:Set.InjOn (fun b:ℕ=>if hb:b< is.length then is[b]'hb else x) flt.toFinset:=by
    intro b1 hb1 b2 hb2 heq;have h1:b1< n:=List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hb1)).1;have h2:b2< n:=List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hb2)).1
    have h1':b1< is.length:=by simpa[n,ms] using h1
    have h2':b2< is.length:=by simpa[n,ms] using h2
    dsimp only at heq;rw[dif_pos h1',dif_pos h2'] at heq;exact hbm.getElem_inj_iff.mp heq
   have hci:flt.Nodup:=(List.nodup_range).filter _
   calc flt.length=flt.toFinset.card:=(List.toFinset_card_of_nodup hci).symm
     _ = (flt.toFinset.image fun b=>if hb:b< is.length then is[b]'hb else x).card:=
         (card_image_of_injOn hcf).symm
     _≤ _:=card_le_card fun z hz=>by
         rcases mem_image.mp hz with ⟨b,hb,rfl⟩;have hcj:=List.mem_filter.mp (List.mem_toFinset.mp hb);have hbn:b< n:=List.mem_range.mp hcj.1
         have hcl:b< is.length:=by simpa[n,ms] using hbn
         rw[dif_pos hcl];have hcm:=hcj.2;simp only[Bool.and_eq_true,bne_iff_ne] at hcm;refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,(hbo _).mp (List.getElem_mem hcl)⟩,?_⟩
         · intro heq;exact hcm.1 (hbm.getElem_inj_iff.mp heq)
         · rw[hbw b hbn] at hcm;exact hcm.2
  have hlb:=z43 o p q hg hiI;change (#({j∈I.erase x | z16 (rOf (insert x R)) (rOf (insert j R))=true}):ℤ) - (rOf (insert x R)).2≤ _ at hlb;split_ifs with hlt
  · exact hcc
  · omega
 have hcn:∀ a (ha:a< n),lbs.getD a 1≤#(insert (is[a]' (by simpa[n,ms] using ha)) R\f (insert (is[a]' (by simpa[n,ms] using ha)) R)):=by
  intro a ha
  have ha':a< is.length:=by simpa[n,ms] using ha
  have hiI:is[a]'ha' ∈I:=(hbo _).mp (List.getElem_mem ha');have hco:lbs.getD a 1=
   (let x:=ms.getD a (0,0)
    let hit:=idxs.any fun b=>
     let y:=ms.getD b (0,0)
     let xy:=(x.1+y.1,x.2+y.2)
     b != a && z16 x y && z16 y x && z16 r xy && z1d r xy
    let b0:=baseLbs.getD a 1
    if hit && b0<2 then 2 else b0):=by
   rw[List.getD_eq_getElem _ _ (by simp[lbs,idxs,ha])];simp[lbs,idxs]
  rw[hco];dsimp only;split_ifs with hfn
  · simp only[Bool.and_eq_true] at hfn
    rcases List.any_eq_true.mp hfn.1 with ⟨b,hb_mem,hb_cond⟩;have hbn:b< n:=List.mem_range.mp hb_mem
    have hcl:b< is.length:=by simpa[n,ms] using hbn
    have hjI:is[b]'hcl ∈I:=(hbo _).mp (List.getElem_mem hcl);simp only[Bool.and_eq_true,bne_iff_ne] at hb_cond;rw[hbw a ha,hbw b hbn] at hb_cond;have hcq:is[a]'ha' ≠ is[b]'hcl:=fun heq=>hb_cond.1.1.1.1 ((hbm.getElem_inj_iff.mp heq).symm)
    have hcr:∀ z∈I,12≤ mg (insert z R)∧mg (insert z R)≤15:=fun z hz=>by
     have:=z3d (w z hz)
     simp only[z17,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at this;rcases this with h | h | h | h | h | h <;> (have hf:=congrArg Prod.fst h;dsimp[rOf] at hf;omega)
    have hcs:12≤ mg R∧mg R<45:=by
     have hct:12≤ r.1:=by
      simp only[p1B,Bool.and_eq_true] at hy;have h:=hy.1.1.1;cases hm:r.1 with | negSucc _ => rw[hm] at h;simp at h | ofNat mn=>rw[hm] at h;simp only[Nat.ble_eq] at h;change (12:ℤ)≤ mn;omega
     have h7d:7*r.2< r.1:=by
      simp only[p1B,Bool.and_eq_true] at hy;have h:=hy.1.1.2;cases hs:r.1 - 7*r.2 with | negSucc _ => rw[hs] at h;simp at h | ofNat k=>
       rw[hs] at h;simp only[Nat.blt_eq] at h;have hk:(k:ℤ)=r.1 - 7*r.2:=hs.symm;omega
     have hcv:r.1 - 16 - 2*r.2<11:=by dsimp[c] at hgf;omega
     dsimp[r,rOf] at hct h7d hcv ⊢;omega
    have hpa:=hp4 (is[a]'ha') (o hiI) (is[b]'hcl) (o hjI)
     (disjoint_left.mp p hiI) (disjoint_left.mp p hjI) hcq
     (q _ hiI) (q _ hjI) hcs.1 hcs.2
     (hcr _ hiI).1 (hcr _ hiI).2 (hcr _ hjI).1 (hcr _ hjI).2
     hb_cond.1.1.1.2 hb_cond.1.1.2 hb_cond.1.2 hb_cond.2
    rcases hpa with ⟨x,hx⟩;have hcx:x∈insert (is[a]'ha') R\f (insert (is[a]'ha') R):=(mem_inter.mp (mem_inter.mp hx).1).1;have hcy:x∈insert (is[b]'hcl) R\f (insert (is[b]'hcl) R):=(mem_inter.mp (mem_inter.mp hx).1).2
    have hxR:x∈R:=by
     have h1:=(mem_sdiff.mp hcx).1;have h2:=(mem_sdiff.mp hcy).1;rcases mem_insert.mp h1 with h | h;· rcases mem_insert.mp h2 with h' | h';exact absurd (h.symm.trans h') hcq;exact h'
     · exact h
    have hxne:is[a]'ha' ≠ x:=fun h=>disjoint_left.mp p hiI (h ▸ hxR)
    exact (by rw[Finset.card_pair hxne]:2=#({is[a]'ha',x}:Finset (ZMod M))).trans_le
     (card_le_card fun z hz=>by
      simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl
      · exact mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,q _ hiI⟩
      · exact hcx)
  · exact hbz a ha
 have hdb:∀ a (ha:a< n),1≤ lbs.getD a 1∧lbs.getD a 1≤4∧
  ¬ (ms.getD a (0,0)=(13,-1)∧lbs.getD a 1=4)∧
  (ms.getD a (0,0)≠(12,-1)→ ms.getD a (0,0)≠(13,-1)→ lbs.getD a 1≤3):=by
  intro a ha
  have ha':a< is.length:=by simpa[n,ms] using ha
  have hiI:is[a]'ha' ∈I:=(hbo _).mp (List.getElem_mem ha');have hdc:=z3d (w _ hiI)
  have hdd:cntFn a (ms.getD a (0,0))≤ n - 1:=by
   rw[hbx]
   have hbi:(idxs.filter fun b=>b != a && z16 (ms.getD a (0,0)) (ms.getD b (0,0))).toFinset⊆(Finset.range n).erase a:=by
    intro b hb;have hf:=List.mem_filter.mp (List.mem_toFinset.mp hb);simp only[Bool.and_eq_true,bne_iff_ne] at hf;exact mem_erase.mpr ⟨hf.2.1,mem_range.mpr (List.mem_range.mp hf.1)⟩
   calc (idxs.filter fun b=>b != a && z16 (ms.getD a (0,0)) (ms.getD b (0,0))).length
         =(idxs.filter fun b=>b != a && z16 (ms.getD a (0,0)) (ms.getD b (0,0))).toFinset.card:=
           (List.toFinset_card_of_nodup (List.nodup_range.filter _)).symm
     _≤((Finset.range n).erase a).card:=card_le_card hbi
     _ = n - 1:=by rw[card_erase_of_mem (mem_range.mpr ha),card_range]
  have hcd:lbs.getD a 1=
   (let x:=ms.getD a (0,0)
    let hit:=idxs.any fun b=>let y:=ms.getD b (0,0);let xy:=(x.1+y.1,x.2+y.2);b != a && z16 x y && z16 y x && z16 r xy && z1d r xy
    let b0:=baseLbs.getD a 1
    if hit && b0<2 then 2 else b0):=by
   rw[List.getD_eq_getElem _ _ (by simp[lbs,idxs,ha])];simp[lbs,idxs]
  have hde:baseLbs.getD a 1=
   (let x:=ms.getD a (0,0)
    let cnt:=cntFn a x
    let need:ℤ:=(cnt:ℤ) - x.2
    if need<1 then 1 else need.toNat):=by
   rw[List.getD_eq_getElem _ _ (by simp[baseLbs,idxs,ha])];simp[baseLbs,idxs]
  have hgain:-1≤(ms.getD a (0,0)).2∧(ms.getD a (0,0)).2≤1:=by
   rw[hbw a ha];simp only[z17,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hdc;rcases hdc with h | h | h | h | h | h <;> (rw[h];norm_num)
  have hn4:n≤4:=by simp[n,hbq];exact hI4
  have hcnt3:(idxs.filter fun b=>b != a && z16 (ms.getD a (0,0)) (ms.getD b (0,0))).length≤3:=by
   rw[hbx] at hdd;omega
  have hlo:1≤ lbs.getD a 1:=by
   rw[hcd,hde];dsimp only;split_ifs <;> omega
  have hhi:lbs.getD a 1≤4:=by
   rw[hcd,hde];dsimp only;rw[hbx];split_ifs <;> omega
  have hdh:ms.getD a (0,0)≠(12,-1)→ ms.getD a (0,0)≠(13,-1)→ lbs.getD a 1≤3:=by
   intro h1 h2
   have h0:0≤(ms.getD a (0,0)).2:=by
    rw[hbw a ha] at h1 h2 ⊢;simp only[z17,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hdc;rcases hdc with h | h | h | h | h | h
    · exact absurd h h1
    · rw[h]
    · exact absurd h h2
    · rw[h]
    · rw[h]
    · rw[h];decide
   rw[hcd,hde];dsimp only;rw[hbx];split_ifs <;> omega
  have hdi:¬ (ms.getD a (0,0)=(13,-1)∧lbs.getD a 1=4):=by
   rintro ⟨hB,hl4⟩
   apply hgk
   have hcnt_le3:(idxs.filter fun b=>b != a && z16 (13,-1) (ms.getD b (0,0))).length≤3:=by
    rwa [← hB]
   have hdj:(idxs.filter fun b=>b != a && z16 (13,-1) (ms.getD b (0,0))).length=3:=by
    rw[hcd,hde,hB] at hl4;dsimp only at hl4;rw[hbx] at hl4;split_ifs at hl4 <;> omega
   have hdk:n=4:=by
    rw[hbx,hB] at hdd;omega
   have hdl:#I=4:=by simpa[n,hbq] using hdk
   refine ⟨hdl,⟨is[a]'ha',hiI,by rwa [← hbw a ha]⟩,fun z hz=>?_⟩;rcases List.mem_iff_getElem.mp ((hbo z).mpr hz) with ⟨b,hb',hbt⟩
   have hbn:b< n:=by simpa[n,ms] using hb'
   by_cases hba:b=a
   · subst hba;rw[← hbt,← hbw b hbn,hB];simp
   · have hdm:(idxs.filter fun c=>c != a && z16 (13,-1) (ms.getD c (0,0))).toFinset=(Finset.range n).erase a:=by
      apply eq_of_subset_of_card_le
      · intro c hc;have hf:=List.mem_filter.mp (List.mem_toFinset.mp hc);simp only[Bool.and_eq_true,bne_iff_ne] at hf;exact mem_erase.mpr ⟨hf.2.1,mem_range.mpr (List.mem_range.mp hf.1)⟩
      · rw[card_erase_of_mem (mem_range.mpr ha),card_range,
         List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        dsimp only[idxs] at hdj;omega
     have hdn:b∈(idxs.filter fun c=>c != a && z16 (13,-1) (ms.getD c (0,0))).toFinset:=by
      rw[hdm];exact mem_erase.mpr ⟨hba,mem_range.mpr hbn⟩
     have hTb:z16 (13,-1) (rOf (insert z R))=true:=by
      have:=(List.mem_filter.mp (List.mem_toFinset.mp hdn)).2
      simp only[Bool.and_eq_true] at this;rw[hbw b hbn,hbt] at this;exact this.2
     have hzm:=z3d (w z hz);simp only[z17,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hzm;rcases hzm with h | h | h | h | h | h
     · rw[h];simp
     · rw[h] at hTb;cases hTb
     · rw[h];simp
     · rw[h];simp
     · rw[h];simp
     · rw[h] at hTb;cases hTb
  exact ⟨hlo,hhi,hdi,hdh⟩
 have hdq:∀ (xs:List ℕ) (f':ℕ→ℕ) (acc:ℕ),
  (xs.map f').foldl (·+·) acc=acc+(xs.map f').sum:=by
  intro xs f';induction xs with
  | nil=>intro acc;simp
  | cons hd tl ih=>intro acc;rw[List.map_cons,List.foldl_cons,ih,List.sum_cons];omega
 set sumBase:ℕ:=(idxs.map fun a=>z18 (ms.getD a (0,0)) / lbs.getD a 1).foldl (·+·) 0
 let wfn:ZMod M→ℚ:=fun i=>(z18 (rOf (insert i R)):ℚ) / (#(insert i R\f (insert i R)):ℚ)
 let tfn:ℕ→ℚ:=fun a=>if ha:a< is.length then wfn (is[a]'ha) else 0
 have hdr: ∑ i∈I,wfn i= ∑ a∈Finset.range n,tfn a:=by
  have h1: ∑ i∈I,wfn i=(is.map wfn).sum:=by
   rw[← show (I.toList.map wfn).sum= ∑ i∈I,wfn i by
    have h:=List.sum_toFinset wfn (Finset.nodup_toList I);rw[Finset.toList_toFinset] at h;exact h.symm]
   exact (hbk.map wfn).sum_eq.symm
  have h2:(is.map wfn).sum= ∑ a∈Finset.range n,tfn a:=by
   have hds:is.length=n:=by simp[n,ms]
   rw[← hds,Finset.sum_range,← List.sum_ofFn]
   congr 1;apply List.ext_getElem (by simp);intro a ha1 ha2;simp[tfn]
  exact h1.trans h2
 have hdt:(sumBase:ℚ)= ∑ a∈Finset.range n,((z18 (ms.getD a (0,0)) / lbs.getD a 1:ℕ):ℚ):=by
  have h1:sumBase=(idxs.map fun a=>z18 (ms.getD a (0,0)) / lbs.getD a 1).sum:=by
   dsimp[sumBase];rw[hdq,zero_add]
  have h2:(idxs.map fun a=>z18 (ms.getD a (0,0)) / lbs.getD a 1).sum=
   ∑ a∈Finset.range n,(z18 (ms.getD a (0,0)) / lbs.getD a 1):=by
   rw[Finset.sum_range,← List.sum_ofFn];congr 1
   apply List.ext_getElem (by simp[idxs]);intro a ha1 ha2;simp[idxs]
  rw[h1,h2];push_cast;rfl
 have hdu:∀ a∈Finset.range n,tfn a≤((z18 (ms.getD a (0,0)) / lbs.getD a 1:ℕ):ℚ):=by
  intro a hex;have ha:a< n:=mem_range.mp hex
  have ha':a< is.length:=by simpa[n,ms] using ha
  have hiI:is[a]'ha' ∈I:=(hbo _).mp (List.getElem_mem ha');have ⟨hlo,hhi,hdi,hdh⟩:=hdb a ha;have hp:=hcn a ha;dsimp[tfn,wfn];rw[dif_pos ha',← hbw a ha]
  have hdc:ms.getD a (0,0)∈z17.map Prod.fst:=by rw[hbw a ha];exact z3d (w _ hiI)
  calc (z18 (ms.getD a (0,0)):ℚ) / #(insert (is[a]'ha') R\f (insert (is[a]'ha') R))
      ≤(z18 (ms.getD a (0,0)):ℚ) / (lbs.getD a 1:ℚ):=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hp)
    _ = ((z18 (ms.getD a (0,0)) / lbs.getD a 1:ℕ):ℚ):=
        z3f hdc hlo hhi hdi
          (fun h=>hdh (by rw[h];decide) (by rw[h];decide))
          (fun h=>hdh (by rw[h];decide) (by rw[h];decide))
          (fun h=>hdh (by rw[h];decide) (by rw[h];decide))
          (fun h=>hdh (by rw[h];decide) (by rw[h];decide))
 have hdv: ∑ i∈I,wfn i≤(sumBase:ℚ):=by
  rw[hdr,hdt];exact sum_le_sum hdu
 have hdw:∀ a∈Finset.range n,∀ δ:ℕ,
  tfn a+(δ:ℚ)≤((z18 (ms.getD a (0,0)) / lbs.getD a 1:ℕ):ℚ)→
  ∑ i∈I,wfn i≤(sumBase:ℚ) - δ:=by
  intro a ha δ hδ;have hsplit1:tfn a+ ∑ b∈(Finset.range n).erase a,tfn b= ∑ b∈Finset.range n,tfn b:=
   Finset.add_sum_erase (Finset.range n) tfn ha
  have hsplit2:((z18 (ms.getD a (0,0)) / lbs.getD a 1:ℕ):ℚ)+
   ∑ b∈(Finset.range n).erase a,((z18 (ms.getD b (0,0)) / lbs.getD b 1:ℕ):ℚ)=
   ∑ b∈Finset.range n,((z18 (ms.getD b (0,0)) / lbs.getD b 1:ℕ):ℚ):=
   Finset.add_sum_erase (Finset.range n) (fun b=>((z18 (ms.getD b (0,0)) / lbs.getD b 1:ℕ):ℚ)) ha
  have hrest: ∑ b∈(Finset.range n).erase a,tfn b≤
   ∑ b∈(Finset.range n).erase a,((z18 (ms.getD b (0,0)) / lbs.getD b 1:ℕ):ℚ):=
   sum_le_sum fun b hb=>hdu b (mem_erase.mp hb).2
  linarith [hdr,hdt]
 let r0s:=idxs.filter fun a=>ms.getD a (0,0)== (12,0)
 let h0s:=idxs.filter fun a=>ms.getD a (0,0)== (15,1)
 have hdx:∀ {l:List ℕ} {t:ℕ} (ht:t< l.length),l.getD t 0=l[t]'ht:=fun ht=>List.getD_eq_getElem _ _ ht;have hdy: ∑ i∈I,wfn i≤((if r0s.length >= 2 && lbs.getD (r0s.getD 0 0) 1== 1 && lbs.getD (r0s.getD 1 0) 1== 1
  then sumBase - 15 else sumBase:ℕ):ℚ):=by
  split_ifs with hv1
  · simp only[Bool.and_eq_true,beq_iff_eq] at hv1
    have hlen2:2≤ r0s.length:=by simpa using hv1.1.1
    set a0:=r0s[0]' (by omega);set a1:=r0s[1]' (by omega)
    have hdz:a0< n:=List.mem_range.mp (List.mem_filter.mp (List.getElem_mem (l:=r0s) (by omega:0< r0s.length))).1
    have hea:a1< n:=List.mem_range.mp (List.mem_filter.mp (List.getElem_mem (l:=r0s) (by omega:1< r0s.length))).1
    have ha0:a0∈Finset.range n:=mem_range.mpr hdz;have ha1:a1∈Finset.range n:=mem_range.mpr hea
    have hed:a0< is.length:=by simpa[n,ms] using hdz
    have hee:a1< is.length:=by simpa[n,ms] using hea
    have hef:r0s.Nodup:=List.nodup_range.filter _
    have heg:a0≠ a1:=fun h=>absurd (hef.getElem_inj_iff.mp h) (by omega)
    have heh:is[a0]'hed ≠ is[a1]'hee:=fun h=>heg (hbm.getElem_inj_iff.mp h)
    have hr0:rOf (insert (is[a0]'hed) R)=(12,0):=by
     have:=(List.mem_filter.mp (List.getElem_mem (l:=r0s) (by omega:0< r0s.length))).2
     rw[hbw a0 hdz] at this;exact beq_iff_eq.mp this
    have hr1:rOf (insert (is[a1]'hee) R)=(12,0):=by
     have:=(List.mem_filter.mp (List.getElem_mem (l:=r0s) (by omega:1< r0s.length))).2
     rw[hbw a1 hea] at this;exact beq_iff_eq.mp this
    have hek:lbs.getD a0 1=1:=by have h:=hv1.1.2;rwa [hdx (by omega:0< r0s.length)] at h
    have hlb1:lbs.getD a1 1=1:=by have h:=hv1.2;rwa [hdx (by omega:1< r0s.length)] at h
    have hem:is[a0]'hed ∈I:=(hbo _).mp (List.getElem_mem hed);have hen:is[a1]'hee ∈I:=(hbo _).mp (List.getElem_mem hee);have heo:2≤#(insert (is[a0]'hed) R\f (insert (is[a0]'hed) R))∨
     2≤#(insert (is[a1]'hee) R\f (insert (is[a1]'hee) R)):=by
     by_contra hno;push Not at hno
     have hep:∀ u∈I,#(insert u R\f (insert u R))<2→ insert u R\f (insert u R)={u}:=fun u hu hc=>by
      have her:u∈insert u R\f (insert u R):=mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,q u hu⟩;have hp:=card_pos.mpr ⟨u,her⟩
      rcases card_eq_one.mp (by omega:#(insert u R\f (insert u R))=1) with ⟨z,hz⟩
      have hm:u=z:=by rw[hz,mem_singleton] at her;exact her
      exact hz.trans (by rw[hm])
     have hes:z16 (12,0) (12,0)=true:=by decide
     exact z40 (_A:=A) ho25 hf_mark (o hem) (o hen)
      (disjoint_left.mp p hem) (disjoint_left.mp p hen) heh hRE
      (by have:=congrArg Prod.fst hr0;dsimp[rOf] at this;omega)
      (by have:=congrArg Prod.snd hr0;dsimp[rOf] at this;omega)
      (by have:=congrArg Prod.fst hr1;dsimp[rOf] at this;omega)
      (by have:=congrArg Prod.snd hr1;dsimp[rOf] at this;omega)
      (hep _ hem hno.1) (hep _ hen hno.2)
      (hg _ hem _ hen heh (by rw[hr0,hr1];exact hes))
      (hg _ hen _ hem heh.symm (by rw[hr0,hr1];exact hes))
    have het:15≤ sumBase:=by
     have h1:=Finset.single_le_sum (f:=fun b=>((z18 (ms.getD b (0,0)) / lbs.getD b 1:ℕ):ℚ)) (fun _ _ => by positivity) ha0
     rw[hbw a0 hdz,hr0,hek,show z18 (12,0) / 1=30 by decide] at h1;rw[← hdt] at h1
     have h1':(30:ℚ)≤(sumBase:ℚ):=by simpa using h1
     exact_mod_cast (by linarith:(15:ℚ)≤(sumBase:ℚ))
    rw[Nat.cast_sub het];rcases heo with h2 | h2
    · refine hdw a0 ha0 15 ?_
      dsimp[tfn,wfn];rw[dif_pos hed,hbw a0 hdz,hr0,hek,show (z18 (12,0):ℚ)=30 by norm_num [z18]]
      have h2q:(2:ℚ)≤#(insert (is[a0]'hed) R\f (insert (is[a0]'hed) R)):=by exact_mod_cast h2
      have:(30:ℚ) / #(insert (is[a0]'hed) R\f (insert (is[a0]'hed) R))≤15:=
       (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2q).trans (by norm_num)
      norm_num [z18];linarith
    · refine hdw a1 ha1 15 ?_
      dsimp[tfn,wfn];rw[dif_pos hee,hbw a1 hea,hr1,hlb1,show (z18 (12,0):ℚ)=30 by norm_num [z18]]
      have h2q:(2:ℚ)≤#(insert (is[a1]'hee) R\f (insert (is[a1]'hee) R)):=by exact_mod_cast h2
      have:(30:ℚ) / #(insert (is[a1]'hee) R\f (insert (is[a1]'hee) R))≤15:=
       (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2q).trans (by norm_num)
      norm_num [z18];linarith
  · exact hdv
 set v1:ℕ:=if r0s.length >= 2 && lbs.getD (r0s.getD 0 0) 1== 1 && lbs.getD (r0s.getD 1 0) 1== 1 then sumBase - 15 else sumBase
 have hev: ∑ i∈I,wfn i≤((if r0s.length >= 3 && z16 r (24,0) && z1d r (24,0) &&
  lbs.getD (r0s.getD 0 0) 1 <= 2 && lbs.getD (r0s.getD 1 0) 1 <= 2 && lbs.getD (r0s.getD 2 0) 1 <= 2
  then Nat.min v1 (sumBase - 5) else v1:ℕ):ℚ):=by
  split_ifs with hv2
  · rw[Nat.cast_min,le_min_iff];refine ⟨hdy,?_⟩;simp only[Bool.and_eq_true,decide_eq_true_eq] at hv2
    have hew:3≤ r0s.length:=by omega
    have hex:∀ t (ht:t< r0s.length),r0s[t]'ht< n:=fun t ht=>List.mem_range.mp (List.mem_filter.mp (List.getElem_mem ht)).1
    set a0:=r0s[0]' (by omega);set a1:=r0s[1]' (by omega);set a2:=r0s[2]' (by omega)
    have hdz:=hex 0 (by omega);have hea:=hex 1 (by omega);have hey:=hex 2 (by omega)
    have hed:a0< is.length:=by simpa[n,ms] using hdz
    have hee:a1< is.length:=by simpa[n,ms] using hea
    have hez:a2< is.length:=by simpa[n,ms] using hey
    have hef:r0s.Nodup:=List.nodup_range.filter _;have hfa:∀ u v (hu:u<3) (hv:v<3),u≠ v→
     is[r0s[u]' (by omega)]' (by simpa[n,ms] using hex u (by omega))≠
     is[r0s[v]' (by omega)]' (by simpa[n,ms] using hex v (by omega)):=fun u v hu hv huv heq=>by
     have h1:r0s[u]' (by omega)=r0s[v]' (by omega):=hbm.getElem_inj_iff.mp heq;exact huv (hef.getElem_inj_iff.mp h1)
    have hfb:=hfa 0 1 (by omega) (by omega) (by omega)
    have hfc:=hfa 0 2 (by omega) (by omega) (by omega)
    have hfd:=hfa 1 2 (by omega) (by omega) (by omega)
    have hrt:∀ t (ht:t< r0s.length),rOf (insert (is[r0s[t]'ht]' (by simpa[n,ms] using hex t ht)) R)=(12,0):=fun t ht=>by
     have:=(List.mem_filter.mp (List.getElem_mem ht)).2
     rw[hbw _ (hex t ht)] at this;exact beq_iff_eq.mp this
    have hr0:=hrt 0 (by omega);have hr1:=hrt 1 (by omega);have hr2:=hrt 2 (by omega)
    have hem:is[a0]'hed ∈I:=(hbo _).mp (List.getElem_mem hed);have hen:is[a1]'hee ∈I:=(hbo _).mp (List.getElem_mem hee);have hfg:is[a2]'hez ∈I:=(hbo _).mp (List.getElem_mem hez)
    have hes:z16 (12,0) (12,0)=true:=by decide
    have hcs:12≤ mg R∧mg R<45:=by
     have hct:12≤ r.1:=by
      simp only[p1B,Bool.and_eq_true] at hy;have h:=hy.1.1.1;cases hm:r.1 with | negSucc _ => rw[hm] at h;simp at h | ofNat mn=>rw[hm] at h;simp only[Nat.ble_eq] at h;change (12:ℤ)≤ mn;omega
     have h7d:7*r.2< r.1:=by
      simp only[p1B,Bool.and_eq_true] at hy;have h:=hy.1.1.2;cases hs:r.1 - 7*r.2 with | negSucc _ => rw[hs] at h;simp at h | ofNat k=>
       rw[hs] at h;simp only[Nat.blt_eq] at h;have hk:(k:ℤ)=r.1 - 7*r.2:=hs.symm;omega
     have hcv:r.1 - 16 - 2*r.2<11:=by dsimp[c] at hgf;omega
     dsimp[r,rOf] at hct h7d hcv ⊢;omega
    have h3ge:3≤#(insert (is[a0]'hed) R\f (insert (is[a0]'hed) R))∨
     3≤#(insert (is[a1]'hee) R\f (insert (is[a1]'hee) R))∨
     3≤#(insert (is[a2]'hez) R\f (insert (is[a2]'hez) R)):=by
     by_contra hno;push Not at hno
     have hfi:∀ u v:ZMod M,u∈I→ v∈I→ u≠ v→ rOf (insert u R)=(12,0)→ rOf (insert v R)=(12,0)→
      ((insert u R\f (insert u R))∩(insert v R\f (insert v R))∩f R).Nonempty:=fun u v hu hv huv hru hrv=>
      hp4 u (o hu) v (o hv) (disjoint_left.mp p hu) (disjoint_left.mp p hv) huv
       (q u hu) (q v hv) hcs.1 hcs.2
       (by have:=congrArg Prod.fst hru;dsimp[rOf] at this;omega)
       (by have:=congrArg Prod.fst hru;dsimp[rOf] at this;omega)
       (by have:=congrArg Prod.fst hrv;dsimp[rOf] at this;omega)
       (by have:=congrArg Prod.fst hrv;dsimp[rOf] at this;omega)
       (by show z16 (rOf (insert u R)) (rOf (insert v R))=true;rw[hru,hrv];exact hes)
       (by show z16 (rOf (insert v R)) (rOf (insert u R))=true;rw[hru,hrv];exact hes)
       (by show z16 r ((rOf (insert u R)).1+(rOf (insert v R)).1,(rOf (insert u R)).2+(rOf (insert v R)).2)=true;rw[hru,hrv];simpa using hv2.1.1.1.1.2)
       (by show z1d r ((rOf (insert u R)).1+(rOf (insert v R)).1,(rOf (insert u R)).2+(rOf (insert v R)).2)=true;rw[hru,hrv];simpa using hv2.1.1.1.2)
     have hfj:rOf (insert (is[a0]'hed) R)=(12,0):=hr0;have hfk:rOf (insert (is[a1]'hee) R)=(12,0):=hr1;exact z41 e hinj hf_mark (o hem) (o hen) (o hfg)
      (disjoint_left.mp p hem) (disjoint_left.mp p hen) (disjoint_left.mp p hfg)
      hfb hfc hfd hRE
      (by have:=congrArg Prod.fst hfj;dsimp[rOf] at this;omega)
      (by have:=congrArg Prod.snd hfj;dsimp[rOf] at this;omega)
      (by have:=congrArg Prod.fst hfk;dsimp[rOf] at this;omega)
      (by have:=congrArg Prod.snd hfk;dsimp[rOf] at this;omega)
      (q _ hem) (q _ hen) (q _ hfg)
      (by omega) (by omega) (by omega)
      (hg _ hem _ hen hfb (by rw[hr0,hr1];exact hes))
      (hg _ hem _ hfg hfc (by rw[hr0,hr2];exact hes))
      (hg _ hen _ hem hfb.symm (by rw[hr0,hr1];exact hes))
      (hg _ hen _ hfg hfd (by rw[hr1,hr2];exact hes))
      (hfi _ _ hem hen hfb hr0 hr1) (hfi _ _ hem hfg hfc hr0 hr2)
    have hfl:∀ t (ht:t< r0s.length),t<3→ lbs.getD (r0s[t]'ht) 1=2:=fun t ht ht3=>by
     have hle:lbs.getD (r0s[t]'ht) 1≤2:=by
      interval_cases t
      · rw[← hdx ht];exact hv2.1.1.2
      · rw[← hdx ht];exact hv2.1.2
      · rw[← hdx ht];exact hv2.2
     have hge:2≤ lbs.getD (r0s[t]'ht) 1:=by
      have hat:=hex t ht;have hco:lbs.getD (r0s[t]'ht) 1=
       (let x:=ms.getD (r0s[t]'ht) (0,0)
        let hit:=idxs.any fun b=>let y:=ms.getD b (0,0);let xy:=(x.1+y.1,x.2+y.2);b != r0s[t]'ht && z16 x y && z16 y x && z16 r xy && z1d r xy
        let b0:=baseLbs.getD (r0s[t]'ht) 1
        if hit && b0<2 then 2 else b0):=by
       rw[List.getD_eq_getElem _ _ (by simp[lbs,idxs,hat])];simp[lbs,idxs]
      rw[hco];dsimp only
      have hfn:(idxs.any fun b=>let y:=ms.getD b (0,0);let xy:=((ms.getD (r0s[t]'ht) (0,0)).1+y.1,(ms.getD (r0s[t]'ht) (0,0)).2+y.2);b != r0s[t]'ht && z16 (ms.getD (r0s[t]'ht) (0,0)) y && z16 y (ms.getD (r0s[t]'ht) (0,0)) && z16 r xy && z1d r xy)=true:=by
       have hfo:∃ u,u<3∧u≠ t:=by interval_cases t <;> [exact ⟨1,by omega,by omega⟩;exact ⟨0,by omega,by omega⟩;exact ⟨0,by omega,by omega⟩]
       rcases hfo with ⟨u,hu3,hut⟩
       refine List.any_eq_true.mpr ⟨r0s[u]' (by omega),List.mem_range.mpr (hex u (by omega)),?_⟩
       have hfp:r0s[u]' (by omega)≠ r0s[t]'ht:=fun h=>hut (hef.getElem_inj_iff.mp h)
       rw[hbw _ hat,hbw _ (hex u (by omega)),hrt t ht,hrt u (by omega)];simp[hfp,hes,hv2.1.1.1.1.2,hv2.1.1.1.2]
      split_ifs with hc
      · exact le_rfl
      · simp only[hfn,Bool.true_and,decide_eq_true_eq,not_lt] at hc;exact hc
     omega
    have hfq:5≤ sumBase:=by
     have h1:=Finset.single_le_sum (f:=fun b=>((z18 (ms.getD b (0,0)) / lbs.getD b 1:ℕ):ℚ)) (fun _ _ => by positivity) (mem_range.mpr hdz)
     rw[hbw a0 hdz,hr0,hfl 0 (by omega) (by omega),show z18 (12,0) / 2=15 by decide] at h1;rw[← hdt] at h1
     have h1':(15:ℚ)≤(sumBase:ℚ):=by simpa using h1
     exact_mod_cast (by linarith:(5:ℚ)≤(sumBase:ℚ))
    rw[Nat.cast_sub hfq];have hfr:∀ (t:ℕ) (ht:t< r0s.length) (_ht3:t<3),
     3≤#(insert (is[r0s[t]'ht]' (by simpa[n,ms] using hex t ht)) R\f (insert (is[r0s[t]'ht]' (by simpa[n,ms] using hex t ht)) R))→
     tfn (r0s[t]'ht)+5≤((z18 (ms.getD (r0s[t]'ht) (0,0)) / lbs.getD (r0s[t]'ht) 1:ℕ):ℚ):=fun t ht ht3 h3=>by
     have hat:=hex t ht;have hfs:r0s[t]'ht< is.length:=by simpa[n,ms] using hat
     dsimp[tfn,wfn];rw[dif_pos hfs,hbw _ hat,hrt t ht,hfl t ht ht3,show (z18 (12,0):ℚ)=30 by norm_num [z18]]
     have h3q:(3:ℚ)≤#(insert (is[r0s[t]'ht]'hfs) R\f (insert (is[r0s[t]'ht]'hfs) R)):=by exact_mod_cast h3
     have:(30:ℚ) / #(insert (is[r0s[t]'ht]'hfs) R\f (insert (is[r0s[t]'ht]'hfs) R))≤10:=
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3q).trans (by norm_num)
     norm_num [z18];linarith
    rcases h3ge with h3 | h3 | h3
    · exact hdw a0 (mem_range.mpr hdz) 5 (hfr 0 (by omega) (by omega) h3)
    · exact hdw a1 (mem_range.mpr hea) 5 (hfr 1 (by omega) (by omega) h3)
    · exact hdw a2 (mem_range.mpr hey) 5 (hfr 2 (by omega) (by omega) h3)
  · exact hdy
 set v2:ℕ:=if r0s.length >= 3 && z16 r (24,0) && z1d r (24,0) &&
  lbs.getD (r0s.getD 0 0) 1 <= 2 && lbs.getD (r0s.getD 1 0) 1 <= 2 && lbs.getD (r0s.getD 2 0) 1 <= 2
  then Nat.min v1 (sumBase - 5) else v1
 have hv3_bd: ∑ i∈I,wfn i≤((if h0s.length >= 3 && lbs.getD (h0s.getD 0 0) 1== 1 &&
  lbs.getD (h0s.getD 1 0) 1== 1 && lbs.getD (h0s.getD 2 0) 1== 1
  then Nat.min v2 (sumBase - 12) else v2:ℕ):ℚ):=by
  split_ifs with hv3
  · rw[Nat.cast_min,le_min_iff];refine ⟨hev,?_⟩;simp only[Bool.and_eq_true,beq_iff_eq] at hv3
    have hew:3≤ h0s.length:=by simpa using hv3.1.1.1
    have hex:∀ t (ht:t< h0s.length),h0s[t]'ht< n:=fun t ht=>List.mem_range.mp (List.mem_filter.mp (List.getElem_mem ht)).1
    set a0:=h0s[0]' (by omega);set a1:=h0s[1]' (by omega);set a2:=h0s[2]' (by omega)
    have hdz:=hex 0 (by omega);have hea:=hex 1 (by omega);have hey:=hex 2 (by omega)
    have hed:a0< is.length:=by simpa[n,ms] using hdz
    have hee:a1< is.length:=by simpa[n,ms] using hea
    have hez:a2< is.length:=by simpa[n,ms] using hey
    have hfu:h0s.Nodup:=List.nodup_range.filter _;have hfa:∀ u v (hu:u<3) (hv:v<3),u≠ v→
     is[h0s[u]' (by omega)]' (by simpa[n,ms] using hex u (by omega))≠
     is[h0s[v]' (by omega)]' (by simpa[n,ms] using hex v (by omega)):=fun u v hu hv huv heq=>by
     have h1:h0s[u]' (by omega)=h0s[v]' (by omega):=hbm.getElem_inj_iff.mp heq;exact huv (hfu.getElem_inj_iff.mp h1)
    have hfb:=hfa 0 1 (by omega) (by omega) (by omega)
    have hfc:=hfa 0 2 (by omega) (by omega) (by omega)
    have hfd:=hfa 1 2 (by omega) (by omega) (by omega)
    have hrt:∀ t (ht:t< h0s.length),rOf (insert (is[h0s[t]'ht]' (by simpa[n,ms] using hex t ht)) R)=(15,1):=fun t ht=>by
     have:=(List.mem_filter.mp (List.getElem_mem ht)).2
     rw[hbw _ (hex t ht)] at this;exact beq_iff_eq.mp this
    have hr0:=hrt 0 (by omega);have hr1:=hrt 1 (by omega);have hr2:=hrt 2 (by omega)
    have hem:is[a0]'hed ∈I:=(hbo _).mp (List.getElem_mem hed);have hen:is[a1]'hee ∈I:=(hbo _).mp (List.getElem_mem hee);have hfg:is[a2]'hez ∈I:=(hbo _).mp (List.getElem_mem hez)
    have hfv:z16 (15,1) (15,1)=true:=by decide
    have heo:2≤#(insert (is[a0]'hed) R\f (insert (is[a0]'hed) R))∨
     2≤#(insert (is[a1]'hee) R\f (insert (is[a1]'hee) R))∨
     2≤#(insert (is[a2]'hez) R\f (insert (is[a2]'hez) R)):=by
     by_contra hno;push Not at hno
     have hep:∀ u∈I,#(insert u R\f (insert u R))<2→ insert u R\f (insert u R)={u}:=fun u hu hc=>by
      have her:u∈insert u R\f (insert u R):=mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,q u hu⟩;have hp:=card_pos.mpr ⟨u,her⟩
      rcases card_eq_one.mp (by omega:#(insert u R\f (insert u R))=1) with ⟨z,hz⟩
      have hm:u=z:=by rw[hz,mem_singleton] at her;exact her
      exact hz.trans (by rw[hm])
     have hfj:rOf (insert (is[a0]'hed) R)=(15,1):=hr0;have hfk:rOf (insert (is[a1]'hee) R)=(15,1):=hr1;exact z42 e hinj hf_mark (o hem) (o hen) (o hfg)
      (disjoint_left.mp p hem) (disjoint_left.mp p hen) (disjoint_left.mp p hfg)
      hfb hfc hfd hRE
      (by have:=congrArg Prod.fst hfj;dsimp[rOf] at this;omega)
      (by have:=congrArg Prod.snd hfj;dsimp[rOf] at this;omega)
      (by have:=congrArg Prod.fst hfk;dsimp[rOf] at this;omega)
      (by have:=congrArg Prod.snd hfk;dsimp[rOf] at this;omega)
      (hep _ hem hno.1) (hep _ hen hno.2.1)
      (hg _ hem _ hen hfb (by rw[hr0,hr1];exact hfv))
      (hg _ hem _ hfg hfc (by rw[hr0,hr2];exact hfv))
      (hg _ hen _ hem hfb.symm (by rw[hr0,hr1];exact hfv))
      (hg _ hen _ hfg hfd (by rw[hr1,hr2];exact hfv))
    have hfw:∀ t (ht:t< h0s.length),t<3→ lbs.getD (h0s[t]'ht) 1=1:=fun t ht ht3=>by
     interval_cases t
     · rw[← hdx ht];exact hv3.1.1.2
     · rw[← hdx ht];exact hv3.1.2
     · rw[← hdx ht];exact hv3.2
    have hfx:12≤ sumBase:=by
     have h1:=Finset.single_le_sum (f:=fun b=>((z18 (ms.getD b (0,0)) / lbs.getD b 1:ℕ):ℚ)) (fun _ _ => by positivity) (mem_range.mpr hdz)
     rw[hbw a0 hdz,hr0,hfw 0 (by omega) (by omega),show z18 (15,1) / 1=24 by decide] at h1;rw[← hdt] at h1
     have h1':(24:ℚ)≤(sumBase:ℚ):=by simpa using h1
     exact_mod_cast (by linarith:(12:ℚ)≤(sumBase:ℚ))
    rw[Nat.cast_sub hfx];have hfy:∀ (t:ℕ) (ht:t< h0s.length) (_ht3:t<3),
     2≤#(insert (is[h0s[t]'ht]' (by simpa[n,ms] using hex t ht)) R\f (insert (is[h0s[t]'ht]' (by simpa[n,ms] using hex t ht)) R))→
     tfn (h0s[t]'ht)+12≤((z18 (ms.getD (h0s[t]'ht) (0,0)) / lbs.getD (h0s[t]'ht) 1:ℕ):ℚ):=fun t ht ht3 h2=>by
     have hat:=hex t ht;have hfs:h0s[t]'ht< is.length:=by simpa[n,ms] using hat
     dsimp[tfn,wfn];rw[dif_pos hfs,hbw _ hat,hrt t ht,hfw t ht ht3,show (z18 (15,1):ℚ)=24 by norm_num [z18]]
     have h2q:(2:ℚ)≤#(insert (is[h0s[t]'ht]'hfs) R\f (insert (is[h0s[t]'ht]'hfs) R)):=by exact_mod_cast h2
     have:(24:ℚ) / #(insert (is[h0s[t]'ht]'hfs) R\f (insert (is[h0s[t]'ht]'hfs) R))≤12:=
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2q).trans (by norm_num)
     norm_num [z18];linarith
    rcases heo with h2 | h2 | h2
    · exact hdw a0 (mem_range.mpr hdz) 12 (hfy 0 (by omega) (by omega) h2)
    · exact hdw a1 (mem_range.mpr hea) 12 (hfy 1 (by omega) (by omega) h2)
    · exact hdw a2 (mem_range.mpr hey) 12 (hfy 2 (by omega) (by omega) h2)
  · exact hev
 set v3:ℕ:=if h0s.length >= 3 && lbs.getD (h0s.getD 0 0) 1== 1 &&
  lbs.getD (h0s.getD 1 0) 1== 1 && lbs.getD (h0s.getD 2 0) 1== 1
  then Nat.min v2 (sumBase - 12) else v2
 have hfz:z1e r ms=if z19.contains r && z1b (r.2+1) (n:ℤ) then v3 - 6 else v3:=by
  have hga:∀ (i:ℕ) (x:ℤ×ℤ) (xs:List ℕ) (acc:ℕ),
   xs.foldl (fun (ac:ℤ) j=>if j != i && z16 x (ms.getD j (0,0)) then ac+1 else ac) (acc:ℤ)=
   @Nat.cast ℤ _ (xs.foldl (fun (ac:ℕ) j=>if j != i && z16 x (ms.getD j (0,0)) then ac+1 else ac) acc):=
   fun i x xs=>by
    induction xs with
    | nil=>intro acc;rfl
    | cons hd tl ih=>
     intro acc;simp only[List.foldl_cons];by_cases h:(hd != i && z16 x (ms.getD hd (0,0)))=true
     · simp only[h,↓reduceIte];exact_mod_cast ih (acc+1)
     · simp only[h,Bool.false_eq_true,↓reduceIte];exact ih acc
  have hgb:baseLbs=idxs.map fun i=>
   let a:=ms.getD i (0,0)
   let cnt:ℤ:=idxs.foldl (fun (acc:ℤ) j=>if j != i && z16 a (ms.getD j (0,0)) then acc+1 else acc) 0
   let need:ℤ:=cnt - a.2
   if need<1 then 1 else need.toNat:=
   List.map_congr_left fun i _ => by
    dsimp only[cntFn];have h:=hga i (ms.getD i (0,0)) idxs 0;rw[Nat.cast_zero] at h;rw[h]
  have hgc:lbs=idxs.map fun i=>
   let a:=ms.getD i (0,0)
   let hit:=idxs.any fun j=>
    let b:=ms.getD j (0,0)
    let ab:=(a.1+b.1,a.2+b.2)
    j != i && z16 a b && z16 b a && z16 r ab && z1d r ab
   let b0:=baseLbs.getD i 1
   if hit && b0<2 then 2 else b0:=rfl
  unfold z1e;change (if z19.contains r && z1b (r.2+1) (n:ℤ) then
   _ - 6 else _)=_
  rw[← hgb,← hgc]
 have hai:(z1e r ms:ℚ)≤6*((r.1 - 16 - 2*r.2:ℚ))+(z18 r:ℚ):=by
  rw[← hae];exact_mod_cast hbv
 rw[hfz] at hai;split_ifs at hai with hsb
 · simp only[Bool.and_eq_true,List.contains_eq_mem,decide_eq_true_eq,z49] at hsb
   have hne:=hal hsb.1 (by simpa[n,hbq] using hsb.2)
   have har:(if r∈z19∧(R\f R).Nonempty then (6:ℚ) else 0)=6:=if_pos ⟨hsb.1,hne⟩;rw[har]
   have hv3_sub:(v3:ℚ) - 6≤((v3 - 6:ℕ):ℚ):=by
    by_cases h6:6≤ v3
    · rw[Nat.cast_sub h6];norm_num
    · have h3q:(v3:ℚ)≤6:=by exact_mod_cast (by omega:v3≤6)
      have h0q:(0:ℚ)≤((v3 - 6:ℕ):ℚ):=by positivity
      linarith
   linarith
 · linarith
theorem z4b {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (hM:M<2^#A)
 {g:ZMod M} (hg1:g∈A) (hg2:2*g∈A) (hg4:4*g∈A) (hg8:8*g∈A)
 (hdist:g≠2*g∧g≠4*g∧g≠8*g∧2*g≠4*g∧2*g≠8*g∧4*g≠8*g) :
 16*g∈A∨16*g=0:=by
 classical
 by_contra hno;push Not at hno
 rcases hno with ⟨h16,h16_0⟩;have c:25≤ addOrderOf g:=z38 hA hM hg1 hg2 hg4 hg8 h16 h16_0 hdist
 set C:Finset (ZMod M):={g,2*g,4*g,8*g}
 set E:Finset (ZMod M):=A\C
 have d:C⊆A:=by
  intro x hx;simp only[C,mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl | rfl | rfl <;> assumption
 have e:#C=4:=by
  simp only[C]
  rw[card_insert_of_notMem (by simp[hdist.1,hdist.2.1,hdist.2.2.1]),
   card_insert_of_notMem (by simp[hdist.2.2.2.1,hdist.2.2.2.2.1]),
   card_insert_of_notMem (by simp[hdist.2.2.2.2.2]),card_singleton]
 have j:#E=#A - 4:=by rw[Finset.card_sdiff_of_subset d,e]
 have h4:4≤#A:=by have:=card_le_card d;rwa [e] at this
 have hpow4:2^#A=16*2^#E:=by
  rw[j];conv_lhs=>rw[show #A=4+(#A - 4) by omega,pow_add];norm_num
 set o:=addOrderOf g
 have l:(o:ZMod M)*g=0:=by simpa[o,nsmul_eq_mul] using addOrderOf_nsmul_eq_zero g
 let mark:Finset (ZMod M)→ ZMod M:=fun S=> ∑ x∈S,x - (#S:ZMod M)*g
 let G:AddSubgroup (ZMod M):=AddSubgroup.zmultiples g
 let fiber:Finset (ZMod M)→ Finset (Finset (ZMod M)):=fun S=>
  E.powerset.filter fun T=>(QuotientAddGroup.mk (mark T):ZMod M ⧸ G)=QuotientAddGroup.mk (mark S)
 let stepSet:Finset (ZMod M)→ Finset ℕ:=fun S=>
  (Finset.Icc 1 o).filter fun k=>∃ T∈fiber S,mark T=mark S+(k:ZMod M)*g
 have m:∀ S⊆E,(stepSet S).Nonempty:=fun S hS=>by
  refine ⟨o,mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,S,?_,by rw[l,add_zero]⟩⟩;exact mem_filter.mpr ⟨mem_powerset.mpr hS,rfl⟩
 let mg:Finset (ZMod M)→ℕ:=fun S=>
  if h:S⊆E then (stepSet S).min' (m S h) else 0
 have n:∀ S⊆E,∃ T∈E.powerset,mark T=mark S+(mg S:ZMod M)*g:=fun S hS=>by
  have hm:=(mem_filter.mp (Finset.min'_mem (stepSet S) (m S hS))).2;rcases hm with ⟨T,hTf,hTm⟩
  exact ⟨T,(mem_filter.mp hTf).1,by rwa [show mg S=(stepSet S).min' (m S hS) from dif_pos hS]⟩
 let f:Finset (ZMod M)→ Finset (ZMod M):=fun S=>
  if h:S⊆E then (n S h).choose else ∅
 have r:∀ S⊆E,f S⊆E:=fun S hS=>by
  dsimp[f];rw[dif_pos hS];exact mem_powerset.mp (n S hS).choose_spec.1
 have s:∀ S⊆E,mark (f S)=mark S+(mg S:ZMod M)*g:=fun S hS=>by
  dsimp[f];rw[dif_pos hS];exact (n S hS).choose_spec.2
 have t:∀ S⊆E,1≤ mg S∧mg S≤ o:=fun S hS=>by
  have u:=mem_filter.mp (Finset.min'_mem (stepSet S) (m S hS));rw[show mg S=(stepSet S).min' (m S hS) from dif_pos hS];exact Finset.mem_Icc.mp u.1
 have v:Set.InjOn f (E.powerset:Set (Finset (ZMod M))):=by
  intro S hS T hT hEq;have w:=mem_powerset.mp hS;have y:=mem_powerset.mp hT
  by_contra hne
  have h1:=s S w;have h2:=s T y;rw[hEq] at h1;have hms:=t S w;have hmt:=t T y;rcases lt_trichotomy (mg S) (mg T) with hlt | heq | hgt
  · have u:mg T - mg S∈stepSet T:=by
     refine mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,S,?_,?_⟩
     · refine mem_filter.mpr ⟨hS,?_⟩
       have hd:mark S - mark T=((mg T - mg S:ℕ):ZMod M)*g:=by
        rw[Nat.cast_sub hlt.le,sub_mul];linear_combination h2 - h1
       have hq:(QuotientAddGroup.mk (mark S - mark T):ZMod M ⧸ G)=0:=by
        rw[QuotientAddGroup.eq_zero_iff];exact ⟨((mg T - mg S:ℕ):ℤ),by change _ • g=_;rw[hd,zsmul_eq_mul];simp⟩
       rw[QuotientAddGroup.mk_sub] at hq;exact sub_eq_zero.mp hq
     · rw[Nat.cast_sub hlt.le,sub_mul];linear_combination h2 - h1
    have z:=Finset.min'_le (stepSet T) (mg T - mg S) u;have ha:mg T=(stepSet T).min' (m T y):=dif_pos y;rw[← ha] at z;omega
  · rw[heq] at h1
    have he:mark S=mark T:=by linear_combination h2 - h1
    exact hne (z35 hA hg1 hg2 hg4 hg8 hdist w y he)
  · have u:mg S - mg T∈stepSet S:=by
     refine mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,T,?_,?_⟩
     · refine mem_filter.mpr ⟨hT,?_⟩
       have hd:mark T - mark S=((mg S - mg T:ℕ):ZMod M)*g:=by
        rw[Nat.cast_sub hgt.le,sub_mul];linear_combination h1 - h2
       have hq:(QuotientAddGroup.mk (mark T - mark S):ZMod M ⧸ G)=0:=by
        rw[QuotientAddGroup.eq_zero_iff];exact ⟨((mg S - mg T:ℕ):ℤ),by change _ • g=_;rw[hd,zsmul_eq_mul];simp⟩
       rw[QuotientAddGroup.mk_sub] at hq;exact sub_eq_zero.mp hq
     · rw[Nat.cast_sub hgt.le,sub_mul];linear_combination h1 - h2
    have z:=Finset.min'_le (stepSet S) (mg S - mg T) u;have hg:mg S=(stepSet S).min' (m S w):=dif_pos w;rw[← hg] at z;omega
 have hh:E.powerset.image f=E.powerset:=
  eq_of_subset_of_card_le
   (Finset.image_subset_iff.mpr fun S hS=>mem_powerset.mpr (r S (mem_powerset.mp hS)))
   (by rw[card_image_of_injOn v])
 have hj: ∑ S∈E.powerset,((#(f S):ℤ) - #S)=0:=by
  rw[sum_sub_distrib,← sum_image (f:=fun T:Finset (ZMod M)=>(#T:ℤ)) v,hh,sub_self]
 have hsum_mg: ∑ S∈E.powerset,mg S≤ M:=by
  let P:=E.powerset.sigma fun S=>Finset.range (mg S)
  have hk:Set.InjOn (fun p:(S:Finset (ZMod M))×ℕ=>mark p.1+(p.2:ZMod M)*g) (P:Set _):=by
   intro ⟨S1,t1⟩ h1 ⟨S2,t2⟩ h2 heq;have hl:S1⊆E:=mem_powerset.mp (mem_sigma.mp h1).1;have hn:S2⊆E:=mem_powerset.mp (mem_sigma.mp h2).1;have ho:t1< mg S1:=mem_range.mp (mem_sigma.mp h1).2;have hr:t2< mg S2:=mem_range.mp (mem_sigma.mp h2).2;have h1o:=t S1 hl;have h2o:=t S2 hn;by_cases hS:S1=S2
   · subst hS
     have h0:((t1:ZMod M) - (t2:ZMod M))*g=0:=by linear_combination heq
     have hs:t1=t2:=by
      rcases lt_trichotomy t1 t2 with h | h | h
      · have hd:((t2 - t1:ℕ):ZMod M)*g=0:=by rw[Nat.cast_sub h.le,sub_mul];linear_combination -h0
        have hu:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr (show (t2 - t1) • g=0 by rwa [nsmul_eq_mul])
        have:=Nat.le_of_dvd (by omega:0< t2 - t1) hu;omega
      · exact h
      · have hd:((t1 - t2:ℕ):ZMod M)*g=0:=by rw[Nat.cast_sub h.le,sub_mul];linear_combination h0
        have hu:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr (show (t1 - t2) • g=0 by rwa [nsmul_eq_mul])
        have:=Nat.le_of_dvd (by omega:0< t1 - t2) hu;omega
     exact Sigma.ext rfl (heq_of_eq hs)
   · exfalso
     have hv:t1≠ t2:=fun ht=>by
      rw[ht] at heq
      exact hS (z35 hA hg1 hg2 hg4 hg8 hdist hl hn (by linear_combination heq))
     have hy:∀ (U V:Finset (ZMod M)) (a b:ℕ),U⊆E→ V⊆E→ a< mg U→ b< mg V→
      a< b→ mark U+(a:ZMod M)*g=mark V+(b:ZMod M)*g→ False:=by
      intro U V a b hU hV _ hb hab heq'
      have u:b - a∈stepSet V:=by
       refine mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by have:=t V hV;omega⟩,U,?_,?_⟩
       · refine mem_filter.mpr ⟨mem_powerset.mpr hU,?_⟩
         have hd:mark U - mark V=((b - a:ℕ):ZMod M)*g:=by
          rw[Nat.cast_sub hab.le,sub_mul];linear_combination heq'
         have hq:(QuotientAddGroup.mk (mark U - mark V):ZMod M ⧸ G)=0:=by
          rw[QuotientAddGroup.eq_zero_iff];exact ⟨((b - a:ℕ):ℤ),by change _ • g=_;rw[hd,zsmul_eq_mul];simp⟩
         rw[QuotientAddGroup.mk_sub] at hq;exact sub_eq_zero.mp hq
       · rw[Nat.cast_sub hab.le,sub_mul];linear_combination heq'
      have z:=Finset.min'_le (stepSet V) (b - a) u;have hz:mg V=(stepSet V).min' (m V hV):=dif_pos hV;rw[← hz] at z;omega
     rcases lt_or_gt_of_ne hv with hlt | hgt
     · exact hy S1 S2 t1 t2 hl hn ho hr hlt heq
     · exact hy S2 S1 t2 t1 hn hl hr ho hgt heq.symm
  calc ∑ S∈E.powerset,mg S=#P:=by simp[P,card_sigma]
    _ = #(P.image fun p=>mark p.1+(p.2:ZMod M)*g):=(card_image_of_injOn hk).symm
    _≤ Fintype.card (ZMod M):=Finset.card_le_univ _
    _ = M:=ZMod.card M
 have haa:∀ S⊆E,p1B ((mg S:ℤ),(#(f S):ℤ) - #S)=true:=fun S hS=>by
  by_cases hbb:f S=S
  · have hac:mg S=o:=by
     have h0:(mg S:ZMod M)*g=0:=by have:=s S hS;rw[hbb] at this;linear_combination -this
     have hu:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr (show (mg S) • g=0 by rwa [nsmul_eq_mul])
     have hmg:=t S hS;exact le_antisymm hmg.2 (Nat.le_of_dvd (by omega) hu)
    rw[hbb,hac,sub_self]
    have hnp1:z15 (15+(o:ℤ)) 4=false:=by
     unfold z15
     rw[show (15+(o:ℤ))=((15+o:ℕ):ℤ) by push_cast;rfl];change (Nat.ble 4 (15+o) && Nat.ble ((15+o) / 8+z14 (15+o)) 4)=false;rw[Bool.and_eq_false_iff];right
     exact Bool.eq_false_iff.mpr fun h=>by have:=Nat.ble_eq.mp h;omega
    have hnp2:z15 (15 - (o:ℤ)) 4=false:=by
     rw[show (15 - (o:ℤ))=Int.negSucc (o - 16) by omega];rfl
    simp only[p1B,z16,Bool.and_eq_true,Bool.not_eq_true'];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · exact Nat.ble_eq.mpr (by omega)
    · exact Nat.blt_eq.mpr (by omega)
    · simpa using hnp1
    · simpa using hnp2
  · exact z36 hA hg1 hg2 hg4 hg8 hdist hS (r S hS) (Ne.symm hbb) (t S hS).1 (s S hS)
 let rOf:=fun S=>((mg S:ℤ),(#(f S):ℤ) - #S)
 let IOf:=fun R=>(E\R).filter fun i=>0< z18 (rOf (insert i R))∧i∉f (insert i R)
 let JOf:=fun R=>(E\R).filter fun i=>rOf (insert i R)∈z19∧i∉f (insert i R)
 have hag:=sum_le_sum fun R hR=>
  z4a hA hinj hg1 hg2 hg4 hg8 h16 h16_0 hdist c r s haa (mem_powerset.mp hR)
 have hah:∀ (wt:Finset (ZMod M)→ℚ),
  (∀ S⊆E,0≤ wt S)→
  (∀ S⊆E,0< wt S→(S\f S).Nonempty)→
  ∑ R∈E.powerset,∑ i∈(E\R).filter (fun i=>0< wt (insert i R)∧i∉f (insert i R)),
   wt (insert i R) / (#(insert i R\f (insert i R)):ℚ)=
  ∑ S∈E.powerset,wt S:=fun wt hnn_wt hpos_wt=>by
  have hL: ∑ R∈E.powerset,∑ i∈(E\R).filter (fun i=>0< wt (insert i R)∧i∉f (insert i R)),
   wt (insert i R) / (#(insert i R\f (insert i R)):ℚ)=
   ∑ p∈((E.powerset.filter fun S=>0< wt S).sigma fun S=>S\f S),wt p.1 / (#(p.1\f p.1):ℚ):=by
   have h1: ∑ R∈E.powerset,∑ i∈(E\R).filter (fun i=>0< wt (insert i R)∧i∉f (insert i R)),
    wt (insert i R) / (#(insert i R\f (insert i R)):ℚ)=
    ∑ q∈(E.powerset.sigma fun R=>(E\R).filter fun i=>0< wt (insert i R)∧i∉f (insert i R)),
     wt (insert q.2 q.1) / (#(insert q.2 q.1\f (insert q.2 q.1)):ℚ):=
    (sum_sigma E.powerset (fun R=>(E\R).filter fun i=>0< wt (insert i R)∧i∉f (insert i R))
     (fun q=>wt (insert q.2 q.1) / (#(insert q.2 q.1\f (insert q.2 q.1)):ℚ))).symm
   rw[h1];refine sum_nbij' (fun q=>⟨insert q.2 q.1,q.2⟩) (fun p=>⟨p.1.erase p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
   · intro ⟨R,i⟩ hq
     have hRE:=mem_powerset.mp (mem_sigma.mp hq).1;have hf':=mem_filter.mp (mem_sigma.mp hq).2;have hiE:=(mem_sdiff.mp hf'.1).1;exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (Finset.insert_subset hiE hRE),hf'.2.1⟩,
      mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,hf'.2.2⟩⟩
   · intro ⟨S,i⟩ hp
     have hSf:=mem_filter.mp (mem_sigma.mp hp).1;have w:=mem_powerset.mp hSf.1;have hi:=mem_sdiff.mp (mem_sigma.mp hp).2;refine mem_sigma.mpr ⟨mem_powerset.mpr (erase_subset _ _ |>.trans w),
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨w hi.1,Finset.notMem_erase _ _⟩,?_,?_⟩⟩
     · rw[insert_erase hi.1];exact hSf.2
     · rw[insert_erase hi.1];exact hi.2
   · intro ⟨R,i⟩ hq;have hiR:=(mem_sdiff.mp (mem_filter.mp (mem_sigma.mp hq).2).1).2;exact Sigma.ext (erase_insert hiR) (heq_of_eq rfl)
   · intro ⟨S,i⟩ hp;have hiS:=(mem_sdiff.mp (mem_sigma.mp hp).2).1;exact Sigma.ext (insert_erase hiS) (heq_of_eq rfl)
   · intro _ _;rfl
  rw[hL,sum_sigma];have hR: ∑ S∈E.powerset.filter (fun S=>0< wt S),∑ _i∈S\f S,wt S / (#(S\f S):ℚ)=
   ∑ S∈E.powerset.filter (fun S=>0< wt S),wt S:=
   sum_congr rfl fun S hS=>by
    have hSf:=mem_filter.mp hS;have hne:=hpos_wt S (mem_powerset.mp hSf.1) hSf.2
    rw[sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr hne).ne')]
  rw[hR]
  exact sum_subset (filter_subset _ _) fun S hS hnot=>by
   have hle:wt S≤0:=le_of_not_gt fun hp=>hnot (mem_filter.mpr ⟨hS,hp⟩);exact le_antisymm hle (hnn_wt S (mem_powerset.mp hS))
 have haq: ∑ R∈E.powerset,∑ i∈IOf R,(z18 (rOf (insert i R)):ℚ) / (#(insert i R\f (insert i R)):ℚ)=
  ∑ S∈E.powerset,(z18 (rOf S):ℚ):=by
  have heq:=hah (fun S=>(z18 (rOf S):ℚ)) (fun _ _ => by positivity) fun S hS hw=>by
   have hwn:0< z18 (rOf S):=by exact_mod_cast hw
   exact (z39 hA hg1 hg2 hg4 hg8 h16 h16_0 hdist c hS r mg s).1 S hS hwn
  rw[← heq]
  refine sum_congr rfl fun R _ => sum_congr (by
   ext i;simp only[IOf,mem_filter]
   exact ⟨fun ⟨h1,h2,h3⟩=>⟨h1,by exact_mod_cast h2,h3⟩,
    fun ⟨h1,h2,h3⟩=>⟨h1,by exact_mod_cast h2,h3⟩⟩) fun _ _ => rfl
 have hat: ∑ R∈E.powerset,(6:ℚ)*(∑ i∈JOf R,(1:ℚ) / (#(insert i R\f (insert i R)):ℚ))=
  ∑ R∈E.powerset,(if rOf R∈z19∧(R\f R).Nonempty then (6:ℚ) else 0):=by
  have heq:=hah (fun S=>if rOf S∈z19∧(S\f S).Nonempty then (6:ℚ) else 0)
   (fun _ _ => by split_ifs <;> norm_num)
   fun S _ hw=>by split_ifs at hw with h;exact h.2;norm_num at hw
  rw[← heq];have hau:∀ R:Finset (ZMod M),
   (E\R).filter (fun i=>rOf (insert i R)∈z19∧i∉f (insert i R))=
   (E\R).filter (fun i=>0<(if rOf (insert i R)∈z19∧(insert i R\f (insert i R)).Nonempty then (6:ℚ) else 0)∧i∉f (insert i R)):=fun R=>by
   ext i;simp only[mem_filter]
   constructor
   · rintro ⟨h1,h2,h3⟩;refine ⟨h1,?_,h3⟩;rw[if_pos ⟨h2,⟨i,mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,h3⟩⟩⟩];norm_num
   · rintro ⟨h1,h2,h3⟩;refine ⟨h1,?_,h3⟩
     by_cases hc:rOf (insert i R)∈z19∧(insert i R\f (insert i R)).Nonempty
     · exact hc.1
     · rw[if_neg hc] at h2;norm_num at h2
  refine sum_congr rfl fun R _ => ?_;rw[mul_sum];change ∑ i∈(E\R).filter (fun i=>rOf (insert i R)∈z19∧i∉f (insert i R)),_ = _;rw[hau R];refine sum_congr rfl fun i hi=>?_;have hav:=(mem_filter.mp hi).2
  have hsec:rOf (insert i R)∈z19:=by
   by_cases hc:rOf (insert i R)∈z19∧(insert i R\f (insert i R)).Nonempty
   · exact hc.1
   · rw[if_neg hc] at hav;exact absurd hav.1 (by norm_num)
  rw[if_pos ⟨hsec,⟨i,mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,hav.2⟩⟩⟩,mul_one_div]
 have hax: ∑ S∈E.powerset,((rOf S).2:ℚ)=0:=by
  have h1:=congrArg (Int.cast:ℤ→ℚ) hj;simpa[rOf] using h1
 have hrhs: ∑ R∈E.powerset,(6*((rOf R).1 - 16 - 2*(rOf R).2:ℚ)+(z18 (rOf R):ℚ)+
  (if rOf R∈z19∧(R\f R).Nonempty then (6:ℚ) else 0))=
  6*((∑ R∈E.powerset,mg R:ℕ):ℚ) - 96*(2:ℚ)^#E+
  ∑ R∈E.powerset,(z18 (rOf R):ℚ)+
  ∑ R∈E.powerset,(if rOf R∈z19∧(R\f R).Nonempty then (6:ℚ) else 0):=by
  have hs1: ∑ R∈E.powerset,(6*((rOf R).1 - 16 - 2*(rOf R).2:ℚ))=
   6*((∑ R∈E.powerset,mg R:ℕ):ℚ) - 96*(2:ℚ)^#E:=by
   simp only[← mul_sum,sum_sub_distrib,sum_const,
    Finset.card_powerset,nsmul_eq_mul,hax,mul_zero,sub_zero,rOf]
   push_cast;ring
  rw[sum_add_distrib,sum_add_distrib,hs1]
 have hlhs: ∑ R∈E.powerset,
  ((∑ i∈IOf R,(z18 (rOf (insert i R)):ℚ) / (#(insert i R\f (insert i R)):ℚ))+
   6*(∑ i∈JOf R,(1:ℚ) / (#(insert i R\f (insert i R)):ℚ)))=
  ∑ S∈E.powerset,(z18 (rOf S):ℚ)+
  ∑ R∈E.powerset,(if rOf R∈z19∧(R\f R).Nonempty then (6:ℚ) else 0):=by
  rw[sum_add_distrib,haq,hat]
 have hge:16*2^#E≤ ∑ R∈E.powerset,mg R:=by
  change ∑ R∈E.powerset,_≤ ∑ R∈E.powerset,_ at hag;rw[hlhs,hrhs] at hag
  have hq:(16*(2:ℚ)^#E)≤((∑ R∈E.powerset,mg R:ℕ):ℚ):=by linarith
  exact_mod_cast hq
 omega
lemma z4c {p:ℕ} (hp:1≤ p) {k t:ℕ}
 (hlo:k≤ t) (f0:ℕ→ℕ) (hsupp0:∀ j,p≤ j→ f0 j=0)
 (hcnt0: ∑ j∈Finset.range p,f0 j≤ k)
 (hsum0: ∑ j∈Finset.range p,f0 j*2^j=t) :
 ∃ f:ℕ→ℕ,(∀ j,p≤ j→ f j=0)∧
  (∑ j∈Finset.range p,f j=k)∧
  (∑ j∈Finset.range p,f j*2^j=t):=by
 have a:∀ s,∀ f:ℕ→ℕ,(∀ j,p≤ j→ f j=0)→
  ∑ j∈Finset.range p,f j+s=k→
  ∑ j∈Finset.range p,f j*2^j=t→
  ∃ f':ℕ→ℕ,(∀ j,p≤ j→ f' j=0)∧
   (∑ j∈Finset.range p,f' j=k)∧
   (∑ j∈Finset.range p,f' j*2^j=t):=by
  intro s;induction s with
  | zero=>intro f hsp hc hs;exact ⟨f,hsp,by omega,hs⟩
  | succ s ih=>
   intro f hsp hc hs
   have b:∃ j∈Finset.range p,1≤ j∧1≤ f j:=by
    by_contra hall;push Not at hall
    have hle: ∑ j∈Finset.range p,f j*2^j≤ ∑ j∈Finset.range p,f j:=
     sum_le_sum fun j hj=>by
      by_cases u:j=0
      · simp[u]
      · have:=hall j hj (by omega);simp[show f j=0 by omega]
    omega
   rcases b with ⟨j,hj,hj1,hfj⟩;have hjlt:j< p:=mem_range.mp hj
   let g:ℕ→ℕ:=fun i=>
    if i=j then f j - 1 else if i=j - 1 then f (j - 1)+2 else f i
   have c:∀ i,p≤ i→ g i=0:=fun i hi=>by
    dsimp[g];rw[if_neg (by omega),if_neg (by omega)];exact hsp i hi
   have d:j - 1∈Finset.range p:=mem_range.mpr (by omega)
   have hc': ∑ i∈Finset.range p,g i= ∑ i∈Finset.range p,f i+1:=by
    have h1:=Finset.add_sum_erase (Finset.range p) g hj;have h2:=Finset.add_sum_erase (Finset.range p) f hj
    have e:j - 1∈(Finset.range p).erase j:=mem_erase.mpr ⟨by omega,d⟩
    have h3:=Finset.add_sum_erase ((Finset.range p).erase j) g e;have h4:=Finset.add_sum_erase ((Finset.range p).erase j) f e;have h: ∑ i∈((Finset.range p).erase j).erase (j - 1),g i=
     ∑ i∈((Finset.range p).erase j).erase (j - 1),f i:=
     sum_congr rfl fun i hi=>by
      have l:i≠ j - 1:=(mem_erase.mp hi).1;have m:i≠ j:=(mem_erase.mp (mem_erase.mp hi).2).1;simp[g,l,m]
    have n:g j=f j - 1:=by simp[g]
    have o:g (j - 1)=f (j - 1)+2:=by simp[g,show j - 1≠ j by omega]
    omega
   have q: ∑ i∈Finset.range p,g i*2^i=t:=by
    have h1:=Finset.add_sum_erase (Finset.range p) (fun i=>g i*2^i) hj;have h2:=Finset.add_sum_erase (Finset.range p) (fun i=>f i*2^i) hj
    have e:j - 1∈(Finset.range p).erase j:=mem_erase.mpr ⟨by omega,d⟩
    have h3:=Finset.add_sum_erase ((Finset.range p).erase j) (fun i=>g i*2^i) e;have h4:=Finset.add_sum_erase ((Finset.range p).erase j) (fun i=>f i*2^i) e;have h: ∑ i∈((Finset.range p).erase j).erase (j - 1),g i*2^i=
     ∑ i∈((Finset.range p).erase j).erase (j - 1),f i*2^i:=
     sum_congr rfl fun i hi=>by
      have l:i≠ j - 1:=(mem_erase.mp hi).1;have m:i≠ j:=(mem_erase.mp (mem_erase.mp hi).2).1;simp[g,l,m]
    have n:g j=f j - 1:=by simp[g]
    have o:g (j - 1)=f (j - 1)+2:=by simp[g,show j - 1≠ j by omega]
    have r:2^j=2*2^(j - 1):=by
     conv_lhs=>rw[show j=(j - 1)+1 by omega,pow_succ]
     ring
    have hstep:(f j - 1)*(2*2^(j - 1))+(f (j - 1)+2)*2^(j - 1)=
     f j*(2*2^(j - 1))+f (j - 1)*2^(j - 1):=by
     have:f j=(f j - 1)+1:=by omega
     conv_rhs=>rw[this]
     ring
    rw[n] at h1;rw[o] at h3;rw[r] at h1 h2;omega
   exact ih g c (by omega) q
 exact a (k - ∑ j∈Finset.range p,f0 j) f0 hsupp0 (by omega) hsum0
lemma z4d {p t:ℕ} (ht:t<2^p) :
 ∃ f:ℕ→ℕ,(∀ j,p≤ j→ f j=0)∧
  (∑ j∈Finset.range p,f j≤ p)∧
  (∑ j∈Finset.range p,f j*2^j=t):=by
 let f:ℕ→ℕ:=fun j=>if j< p then (t / 2^j) % 2 else 0
 refine ⟨f,fun j hj=>by simp[f];omega,?_,?_⟩
 · calc ∑ j∈Finset.range p,f j≤ ∑ _j∈Finset.range p,1:=
         sum_le_sum fun j hj=>by simp[f,mem_range.mp hj];omega
     _ = p:=by simp
 · have a:∀ q s,s<2^q→
    ∑ j∈Finset.range q,((s / 2^j) % 2)*2^j=s:=fun q=>by
    induction q with
    | zero=>intro s hs;simp at hs ⊢;omega
    | succ q ih=>
     intro s hs;rw[sum_range_succ'];have h1: ∑ j∈Finset.range q,((s / 2^(j+1)) % 2)*2^(j+1)=
      2* ∑ j∈Finset.range q,(((s / 2) / 2^j) % 2)*2^j:=by
      rw[mul_sum];refine sum_congr rfl fun j _ => ?_;rw[pow_succ',Nat.div_div_eq_div_mul];ring
     rw[h1,ih (s / 2) (by rw[pow_succ'] at hs;omega)];simp;omega
   calc ∑ j∈Finset.range p,f j*2^j
       = ∑ j∈Finset.range p,((t / 2^j) % 2)*2^j:=
         sum_congr rfl fun j hj=>by simp[f,mem_range.mp hj]
     _ = t:=a p t ht
lemma z4e {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A) (hM:M<2^#A) {g:ZMod M} {p:ℕ} (hp:4≤ p)
 (hmem:∀ k< p,(2^k:ZMod M)*g∈A)
 (hdist:∀ i j,i< p→ j< p→ i≠ j→(2^i:ZMod M)*g≠(2^j:ZMod M)*g)
 (hzero:(2^p:ZMod M)*g=0) (h0:(0:ZMod M)∉A):False:=by
 classical
 let W:=2^p
 have hW_pos:0< W:=by positivity
 have a:addOrderOf g=W:=by
  have b:addOrderOf g∣W:=
   addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by simpa[W,nsmul_eq_mul] using hzero)
  rcases Nat.dvd_prime_pow Nat.prime_two |>.mp b with ⟨r,hrle,hr⟩;by_cases hlt:r< p
  · exfalso
    have c:(2^r:ZMod M)*g=0:=by
     have:=addOrderOf_nsmul_eq_zero g;rw[hr,nsmul_eq_mul] at this;exact_mod_cast this
    have d:(2^(p - 1):ZMod M)*g=0:=by
     rw[show (2^(p - 1):ZMod M)=(2^(p - 1 - r):ZMod M)*(2^r:ZMod M) by
      rw[← pow_add,show p - 1 - r+r=p - 1 by omega],mul_assoc,c,mul_zero]
    exact h0 (d ▸ hmem (p - 1) (by omega))
  · have:r=p:=by omega
    rwa [this] at hr
 let C:Finset (ZMod M):=(Finset.range p).image fun k=>(2^k:ZMod M)*g
 have e:C⊆A:=fun x hx=>by
  rcases mem_image.mp hx with ⟨k,hk,rfl⟩;exact hmem k (mem_range.mp hk)
 have l:Set.InjOn (fun k:ℕ=>(2^k:ZMod M)*g) (Finset.range p:Set ℕ):=
  fun i hi j hj heq=>by
   by_contra hne
   exact hdist i j (mem_range.mp hi) (mem_range.mp hj) hne heq
 have n:#C=p:=by rw[card_image_of_injOn l,card_range]
 have o: ∑ x∈C,x=((W - 1:ℕ):ZMod M)*g:=by
  rw[sum_image l,← sum_mul];congr 1;rw[show W - 1= ∑ k∈Finset.range p,2^k from (z4 p).symm,Nat.cast_sum]
  exact sum_congr rfl fun k _ => by rw[Nat.cast_pow,Nat.cast_ofNat]
 let E:Finset (ZMod M):=A\C
 have s:#E=#A - p:=by rw[Finset.card_sdiff_of_subset e,n]
 have u:E⊆A:=sdiff_subset
 have v:g∈C:=mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩
 have w:g∈A:=e v;have y:g∉E:=fun h=>(mem_sdiff.mp h).2 v;have ha:Disjoint C E:=disjoint_sdiff_self_right
 let mark:Finset (ZMod M)→ ZMod M:=fun S=> ∑ x∈S,x - (#S:ZMod M)*g
 have hb:∀ (S T:Finset (ZMod M)) (k_cnt t:ℕ) (extra:ℕ) (f:ℕ→ℕ),
  S⊆E→ T⊆E→
  (∀ j,p≤ j→ f j=0)→
  (∑ j∈Finset.range p,f j=k_cnt)→
  (∑ j∈Finset.range p,f j*2^j=t)→
  k_cnt+extra+#T=p+#S→
  ∑ x∈T,x+(t:ZMod M)*g+(extra:ZMod M)*g= ∑ x∈S,x+((W - 1:ℕ):ZMod M)*g→
  S=T:=fun S T k_cnt t extra f hv hw hsp hfc hfs hlen hsum=>by
  let mult:ZMod M→ℕ:=fun x=>
   (if x∈T then 1 else 0)+(if x∈E\S then 1 else 0)+
   (if x=g then extra else 0)+
   ∑ j∈Finset.range p,if x=(2^j:ZMod M)*g then f j else 0
  have hc: ∑ x∈A,mult x=#A:=by
   have h1: ∑ x∈A,(if x∈T then 1 else 0)=#T:=by
    simp[Finset.sum_ite,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (hw.trans u)]
   have h2: ∑ x∈A,(if x∈E\S then 1 else 0)=#(E\S):=by
    rw[Finset.sum_ite,sum_const,smul_eq_mul,mul_one,sum_const_zero,add_zero,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (sdiff_subset.trans u)]
   have h3: ∑ x∈A,(if x=g then extra else 0)=extra:=by simp[w]
   have h4: ∑ x∈A,(∑ j∈Finset.range p,if x=(2^j:ZMod M)*g then f j else 0)=k_cnt:=by
    rw[sum_comm]
    calc ∑ j∈Finset.range p,∑ x∈A,(if x=(2^j:ZMod M)*g then f j else 0)
        = ∑ j∈Finset.range p,f j:=sum_congr rfl fun j hj=>by
          simp[hmem j (mem_range.mp hj)]
      _ = k_cnt:=hfc
   simp only[mult,sum_add_distrib,h1,h2,h3,h4];rw[Finset.card_sdiff_of_subset hv,s]
   have:=card_le_card hv;have:=card_le_card e
   omega
  have he: ∑ x∈A,(mult x:ZMod M)*x= ∑ x∈A,x:=by
   have h1: ∑ x∈A,(if x∈T then (1:ZMod M) else 0)*x= ∑ x∈T,x:=by
    simp[ite_mul,Finset.sum_ite,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (hw.trans u)]
   have h2: ∑ x∈A,(if x∈E\S then (1:ZMod M) else 0)*x= ∑ x∈E\S,x:=by
    simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite,sum_const_zero,add_zero,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (sdiff_subset.trans u)]
   have h3: ∑ x∈A,(if x=g then (extra:ZMod M) else 0)*x=(extra:ZMod M)*g:=by
    simp[ite_mul,w]
   have h4: ∑ x∈A,(∑ j∈Finset.range p,if x=(2^j:ZMod M)*g then (f j:ZMod M) else 0)*x=
    (t:ZMod M)*g:=by
    simp_rw[sum_mul];rw[sum_comm]
    calc ∑ j∈Finset.range p,∑ x∈A,(if x=(2^j:ZMod M)*g then (f j:ZMod M) else 0)*x
        = ∑ j∈Finset.range p,(f j:ZMod M)*((2^j:ZMod M)*g):=
          sum_congr rfl fun j hj=>by simp[ite_mul,hmem j (mem_range.mp hj)]
      _ = (∑ j∈Finset.range p,(f j*2^j:ℕ):ℕ)*g:=by
          rw[Nat.cast_sum,sum_mul]
          exact sum_congr rfl fun j _ => by push_cast;ring
      _ = (t:ZMod M)*g:=by rw[hfs]
   have hf: ∑ x∈A,(mult x:ZMod M)*x=
    (∑ x∈T,x+(t:ZMod M)*g+(extra:ZMod M)*g)+ ∑ x∈E\S,x:=by
    have: ∑ x∈A,(mult x:ZMod M)*x=
     ∑ x∈A,((if x∈T then (1:ZMod M) else 0)*x+(if x∈E\S then (1:ZMod M) else 0)*x+
      (if x=g then (extra:ZMod M) else 0)*x+
      (∑ j∈Finset.range p,if x=(2^j:ZMod M)*g then (f j:ZMod M) else 0)*x):=
     sum_congr rfl fun x _ => by dsimp[mult];push_cast;ring
    rw[this,sum_add_distrib,sum_add_distrib,sum_add_distrib,h1,h2,h3,h4];ring
   have hg: ∑ x∈A,x= ∑ x∈S,x+((W - 1:ℕ):ZMod M)*g+ ∑ x∈E\S,x:=by
    have hh:A=C∪E:=by ext x;simp[E];tauto
    rw[hh,sum_union ha,o,← Finset.sum_sdiff hv];ring
   rw[hf,hsum,hg]
  ext x
  constructor
  · intro hxS
    have hl:=hA mult hc he x (u (hv hxS));have hn:∀ j∈Finset.range p,x≠(2^j:ZMod M)*g:=fun j hj heq=>
     (mem_sdiff.mp (hv hxS)).2 (mem_image.mpr ⟨j,hj,heq.symm⟩)
    have ho:x≠ g:=fun heq=>y (heq ▸ hv hxS);have hs:x∉E\S:=fun h=>(mem_sdiff.mp h).2 hxS;dsimp[mult] at hl;simp only[hs,↓reduceIte,ho,add_zero] at hl;have hz: ∑ j∈Finset.range p,(if x=(2^j:ZMod M)*g then f j else 0)=0:=
     sum_eq_zero fun j hj=>if_neg (hn j hj)
    rw[hz,add_zero] at hl;by_contra hnt;simp[hnt] at hl
  · intro hxT
    have hl:=hA mult hc he x (u (hw hxT));have hn:∀ j∈Finset.range p,x≠(2^j:ZMod M)*g:=fun j hj heq=>
     (mem_sdiff.mp (hw hxT)).2 (mem_image.mpr ⟨j,hj,heq.symm⟩)
    have ho:x≠ g:=fun heq=>y (heq ▸ hw hxT);dsimp[mult] at hl;simp only[hxT,↓reduceIte,ho,add_zero] at hl;have hz: ∑ j∈Finset.range p,(if x=(2^j:ZMod M)*g then f j else 0)=0:=
     sum_eq_zero fun j hj=>if_neg (hn j hj)
    rw[hz,add_zero] at hl
    by_contra hns;have hES:x∈E\S:=mem_sdiff.mpr ⟨hw hxT,hns⟩;simp[hES] at hl
 let G:AddSubgroup (ZMod M):=AddSubgroup.zmultiples g
 have hu:Set.InjOn (fun S:Finset (ZMod M)=>(QuotientAddGroup.mk (mark S):ZMod M ⧸ G)) (E.powerset:Set _):=by
  intro S hS T hT heq;have hv:=mem_powerset.mp hS;have hw:=mem_powerset.mp hT
  have hy:mark T - mark S∈G:=(QuotientAddGroup.eq_zero_iff (mark T - mark S)).mp (by rw[QuotientAddGroup.mk_sub];exact sub_eq_zero.mpr heq.symm)
  rcases hy with ⟨z,hz⟩
  have hz':mark T - mark S=((z.emod W).toNat:ZMod M)*g:=by
   have hW0:((W:ℤ) • g)=0:=by rw[natCast_zsmul,nsmul_eq_mul];exact_mod_cast hzero
   have hmod_nn:0≤ z % W:=Int.emod_nonneg z (by positivity)
   calc mark T - mark S=z • g:=hz.symm
     _ = ((W:ℤ)*(z / W)+z % W) • g:=by rw[Int.mul_ediv_add_emod z W]
     _ = (z / W) • ((W:ℤ) • g)+(z % W) • g:=by rw[add_zsmul,mul_comm (W:ℤ),mul_zsmul]
     _ = ((z.emod W).toNat:ZMod M)*g:=by
         rw[hW0,zsmul_zero,zero_add];change ((z.emod W) • g)=_
         have hnn:0≤ z.emod W:=Int.emod_nonneg z (by positivity)
         rw[show (z.emod W)=((z.emod W).toNat:ℤ) from (Int.toNat_of_nonneg hnn).symm,natCast_zsmul,nsmul_eq_mul,Int.toNat_natCast]
  set k:=(z % (W:ℤ)).toNat
  have hkl:k< W:=by
   have:=Int.emod_lt_of_pos z (by positivity:(0:ℤ)< W)
   have:=Int.emod_nonneg z (by positivity:(W:ℤ)≠0)
   omega
  have hae:∀ U V:Finset (ZMod M),U⊆E→ V⊆E→∀ m:ℕ,m≤ W / 2→
   mark V=mark U+(m:ZMod M)*g→ U=V:=fun U V hU hV m hm hmk=>by
   have hW_ge:16≤ W:=by
    calc 16=2^4:=by norm_num
      _≤2^p:=Nat.pow_le_pow_right (by norm_num) hp
   have hm_le:m≤2^(p - 1):=by
    have:W=2*2^(p - 1):=by
     dsimp[W];conv_lhs=>rw[show p=(p - 1)+1 by omega,pow_succ]
     ring
    omega
   by_cases hd:#V≤#U
   ·
    have haf:W - 1 - m<2^p:=by dsimp[W];omega
    have hag:p≤ W - 1 - m:=by
     have hah:∀ q,4≤ q→2*q+2≤2^q:=fun q hq=>by
      induction q,hq using Nat.le_induction with
      | base=>norm_num
      | succ r hr ih=>
       calc 2*(r+1)+2≤2*(2*r+2):=by omega
         _≤2*2^r:=Nat.mul_le_mul_left 2 ih
         _ = 2^(r+1):=by rw[pow_succ']
     have h2p:=hah p hp;have hW_def:W=2^p:=rfl
     have hm_half:2*m≤2^p:=by omega
     omega
    rcases z4d haf with ⟨f0,hsp0,hc0,hs0⟩
    rcases z4c (by omega:1≤ p) hag f0 hsp0 hc0 hs0 with ⟨f,hsp,hfc,hfs⟩
    refine hb U V p (W - 1 - m) (#U - #V) f hU hV hsp hfc hfs (by omega) ?_;have hW1:((W - 1 - m:ℕ):ZMod M)=((W - 1:ℕ):ZMod M) - (m:ZMod M):=
     Nat.cast_sub (by omega)
    have hUV:((#U - #V:ℕ):ZMod M)=(#U:ZMod M) - (#V:ZMod M):=Nat.cast_sub hd;rw[hW1,hUV];dsimp[mark] at hmk;linear_combination hmk
   ·
    have hd':#U+1≤#V:=by omega
    have hW1_eq:(W:ZMod M)*g=0:=by simpa[W] using hzero
    have h2W:2*2^(p - 1)=W:=by
     dsimp[W];conv_rhs=>rw[show p=(p - 1)+1 by omega,pow_succ]
     ring
    have ham:∃ f0:ℕ→ℕ,(∀ j,p≤ j→ f0 j=0)∧
     (∑ j∈Finset.range p,f0 j≤ p+1)∧
     (∑ j∈Finset.range p,f0 j*2^j=W+m):=by
     by_cases hmlt:m<2^(p - 1)
     · rcases z4d hmlt with ⟨fb,hspb,hcb,hsb⟩
       refine ⟨fun j=>if j=p - 1 then fb j+2 else fb j,fun j hj=>by
        dsimp only;rw[if_neg (by omega)];exact hspb j (by omega),?_,?_⟩
       · have hpm:p - 1∈Finset.range p:=mem_range.mpr (by omega)
         have h1:=Finset.add_sum_erase (Finset.range p) (fun j=>if j=p - 1 then fb j+2 else fb j) hpm;have h2:=Finset.add_sum_erase (Finset.range p) fb hpm;have hao:fb (p - 1)=0:=hspb (p - 1) le_rfl;have hr: ∑ j∈(Finset.range p).erase (p - 1),(if j=p - 1 then fb j+2 else fb j)=
          ∑ j∈(Finset.range p).erase (p - 1),fb j:=
          sum_congr rfl fun j hj=>if_neg (mem_erase.mp hj).1
         have hap: ∑ j∈Finset.range p,fb j= ∑ j∈Finset.range (p - 1),fb j:=by
          conv_lhs=>rw[show p=(p - 1)+1 by omega,sum_range_succ,hao,add_zero]
         have haq: ∑ j∈Finset.range p,(if j=p - 1 then fb j+2 else fb j)=
          ∑ j∈Finset.range p,fb j+2:=by
          rw[← h1,← h2,hr];simp only[↓reduceIte,hao];omega
         have har: ∑ j∈Finset.range p,(fun j=>if j=p - 1 then fb j+2 else fb j) j=
          ∑ j∈Finset.range p,fb j+2:=haq
         rw[har,hap];omega
       · have hpm:p - 1∈Finset.range p:=mem_range.mpr (by omega)
         have h1:=Finset.add_sum_erase (Finset.range p) (fun j=>(if j=p - 1 then fb j+2 else fb j)*2^j) hpm;have h2:=Finset.add_sum_erase (Finset.range p) (fun j=>fb j*2^j) hpm;have hao:fb (p - 1)=0:=hspb (p - 1) le_rfl;have hr: ∑ j∈(Finset.range p).erase (p - 1),(if j=p - 1 then fb j+2 else fb j)*2^j=
          ∑ j∈(Finset.range p).erase (p - 1),fb j*2^j:=
          sum_congr rfl fun j hj=>by simp[if_neg (mem_erase.mp hj).1]
         have hap: ∑ j∈Finset.range p,fb j*2^j= ∑ j∈Finset.range (p - 1),fb j*2^j:=by
          conv_lhs=>rw[show p=(p - 1)+1 by omega,sum_range_succ,hao];simp
         have h1':(fb (p - 1)+2)*2^(p - 1)+ ∑ x∈(Finset.range p).erase (p - 1),fb x*2^x=
          ∑ x∈Finset.range p,(if x=p - 1 then fb x+2 else fb x)*2^x:=by
          rw[← hr];simpa using h1
         simp only[hao,zero_mul,zero_add] at h1' h2;rw[h1'.symm,h2,hap,hsb,← h2W]
     · have hmeq:m=2^(p - 1):=by omega
       refine ⟨fun j=>if j=p - 1 then 3 else 0,fun j hj=>if_neg (by omega),?_,?_⟩
       · have hpm:p - 1∈Finset.range p:=mem_range.mpr (by omega)
         rw[Finset.sum_ite_eq' (Finset.range p) (p - 1) (fun _ => 3),if_pos hpm];omega
       · have hpm:p - 1∈Finset.range p:=mem_range.mpr (by omega)
         rw[sum_congr rfl fun j _ => show (if j=p - 1 then 3 else 0)*2^j=if j=p - 1 then 3*2^j else 0 by split_ifs <;> simp];rw[Finset.sum_ite_eq' (Finset.range p) (p - 1) (fun j=>3*2^j),if_pos hpm,hmeq];linarith [h2W]
    rcases ham with ⟨f0,hsp0,hc0,hs0⟩
    have hau:p+1≤ W+m:=by
     have hah:∀ q,4≤ q→2*q+2≤2^q:=fun q hq=>by
      induction q,hq using Nat.le_induction with
      | base=>norm_num
      | succ r hr ih=>
       calc 2*(r+1)+2≤2*(2*r+2):=by omega
         _≤2*2^r:=Nat.mul_le_mul_left 2 ih
         _ = 2^(r+1):=by rw[pow_succ']
     have h2p:=hah p hp;dsimp[W];omega
    rcases z4c (by omega:1≤ p) hau f0 hsp0 hc0 hs0 with ⟨f,hsp,hfc,hfs⟩
    exact (hb V U (p+1) (W+m) (#V - #U - 1) f hV hU hsp hfc hfs (by omega) (by
     have hVU:((#V - #U - 1:ℕ):ZMod M)=(#V:ZMod M) - (#U:ZMod M) - 1:=by
      rw[Nat.cast_sub (by omega:1≤#V - #U),Nat.cast_sub (by omega:#U≤#V),Nat.cast_one]
     have hW1:((W - 1:ℕ):ZMod M)=(W:ZMod M) - 1:=by rw[Nat.cast_sub (by omega:1≤ W),Nat.cast_one]
     rw[hVU,hW1,Nat.cast_add];dsimp[mark] at hmk;linear_combination -hmk)).symm
  by_cases hbb:k≤ W / 2
  · exact hae S T hv hw k hbb (by linear_combination hz')
  · have hk':W - k≤ W / 2:=by
     have:W=2*(W / 2):=by
      dsimp[W];rw[show p=(p - 1)+1 by omega,pow_succ'];omega
     omega
    have hmk':mark S=mark T+((W - k:ℕ):ZMod M)*g:=by
     rw[Nat.cast_sub hkl.le,sub_mul,show (W:ZMod M)*g=0 by simpa[W] using hzero,zero_sub]
     linear_combination -hz'
    exact (hae T S hw hv (W - k) hk' hmk').symm
 have hay:Fintype.card (ZMod M ⧸ G)*addOrderOf g=M:=by
  have:=AddSubgroup.index_mul_card G
  rw[AddSubgroup.index_eq_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
   show Fintype.card G=addOrderOf g from by
    rw[show Fintype.card G=Nat.card G from (Nat.card_eq_fintype_card).symm];exact Nat.card_zmultiples g] at this
  simpa[ZMod.card M] using this
 have haz:2^#E≤ Fintype.card (ZMod M ⧸ G):=by
  calc 2^#E=#E.powerset:=(Finset.card_powerset E).symm
    _ = #(E.powerset.image fun S=>(QuotientAddGroup.mk (mark S):ZMod M ⧸ G)):=
        (card_image_of_injOn hu).symm
    _≤ Fintype.card (ZMod M ⧸ G):=Finset.card_le_univ _
 have hge_M:2^#A≤ M:=by
  have h4:p≤#A:=by have:=card_le_card e;rwa [n] at this
  calc 2^#A=2^#E*2^p:=by rw[← pow_add,s,show #A - p+p=#A by omega]
    _≤ Fintype.card (ZMod M ⧸ G)*addOrderOf g:=by rw[a];exact Nat.mul_le_mul_right _ haz
    _ = M:=hay
 omega
lemma z4f {M:ℕ} {A C:Finset (ZMod M)}
 (hA:IsValidMod A) (h0:(0:ZMod M)∉A) (hCA:C⊆A)
 (hpred:∀ c∈C,∃ c' ∈C,2*c' =c)
 {S:Finset (ZMod M)} (hSA:S⊆A) (hkept:¬ C⊆S)
 {m:ZMod M→ℕ} (hlen: ∑ x∈A,m x≤#S)
 (hsum: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈S,x) :
 ∀ x∈A,m x=if x∈S then 1 else 0:=by
 classical
 have ⟨c0,hc0C,hc0S⟩:∃ c∈C,c∉S:=by
  by_contra hall;push Not at hall;exact hkept hall
 let m0:ZMod M→ℕ:=fun x=>m x+if x∈A\S then 1 else 0
 have a: ∑ x∈A,(m0 x:ZMod M)*x= ∑ x∈A,x:=by
  calc ∑ x∈A,(m0 x:ZMod M)*x
      = ∑ x∈A,(m x:ZMod M)*x+ ∑ x∈A,(if x∈A\S then (1:ZMod M) else 0)*x:=by
        rw[← sum_add_distrib];exact sum_congr rfl fun x _ => by dsimp[m0];push_cast;ring
    _ = ∑ x∈S,x+ ∑ x∈A\S,x:=by
        rw[hsum];congr 1;simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite,sum_const_zero,add_zero,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sdiff_subset]
    _ = ∑ x∈A,x:=by rw[add_comm];exact Finset.sum_sdiff hSA
 have hm0_len: ∑ x∈A,m0 x≤#A:=by
  have h1: ∑ x∈A,(if x∈A\S then 1 else 0)=#(A\S):=by
   rw[Finset.sum_ite,sum_const,smul_eq_mul,mul_one,sum_const_zero,add_zero,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sdiff_subset]
  rw[show ∑ x∈A,m0 x= ∑ x∈A,m x+ ∑ x∈A,(if x∈A\S then 1 else 0) from sum_add_distrib,h1,
   Finset.card_sdiff_of_subset hSA]
  have:=card_le_card hSA;omega
 have b:1≤ m0 c0:=by dsimp[m0];rw[if_pos (mem_sdiff.mpr ⟨hCA hc0C,hc0S⟩)];omega
 have e:∀ d,∀ (n:ZMod M→ℕ) (c:ZMod M),c∈C→1≤ n c→
  ∑ x∈A,n x+(d+1)=#A→
  ∑ x∈A,(n x:ZMod M)*x= ∑ x∈A,x→ False:=fun d=>by
  induction d with
  | zero=>
   intro n c hcC hnc hl hs;rcases hpred c hcC with ⟨c',hc'C,h2c' ⟩;have f:c∈A:=hCA hcC;have g:c' ∈A:=hCA hc'C
   have j:c≠ c':=fun heq=>h0 ((show c' =0 by linear_combination h2c' +heq) ▸ g)
   let n':ZMod M→ℕ:=fun x=>if x=c then n c - 1 else if x=c' then n c' +2 else n x
   have hnc'_ge:2≤ n' c':=by dsimp[n'];rw[if_neg j.symm,if_pos rfl];omega
   have h1:=Finset.add_sum_erase A n' f;have h2:=Finset.add_sum_erase A n f;have k:c' ∈A.erase c:=mem_erase.mpr ⟨j.symm,g⟩;have h3:=Finset.add_sum_erase (A.erase c) n' k;have h4:=Finset.add_sum_erase (A.erase c) n k;have l: ∑ x∈(A.erase c).erase c',n' x= ∑ x∈(A.erase c).erase c',n x:=
    sum_congr rfl fun x hx=>by
     have o:=(mem_erase.mp hx).1;have p:=(mem_erase.mp (mem_erase.mp hx).2).1;simp[n',o,p]
   have q: ∑ x∈A,n' x=#A:=by
    have r:n' c=n c - 1:=by simp[n']
    have s:n' c' =n c' +2:=by simp[n',j.symm]
    omega
   have t: ∑ x∈A,(n' x:ZMod M)*x= ∑ x∈A,x:=by
    have u:=Finset.add_sum_erase A (fun x=>(n' x:ZMod M)*x) f;have v:=Finset.add_sum_erase A (fun x=>(n x:ZMod M)*x) f;have w:=Finset.add_sum_erase (A.erase c) (fun x=>(n' x:ZMod M)*x) k;have y:=Finset.add_sum_erase (A.erase c) (fun x=>(n x:ZMod M)*x) k;have z: ∑ x∈(A.erase c).erase c',(n' x:ZMod M)*x= ∑ x∈(A.erase c).erase c',(n x:ZMod M)*x:=
     sum_congr rfl fun x hx=>by
      have o:=(mem_erase.mp hx).1;have p:=(mem_erase.mp (mem_erase.mp hx).2).1;simp[n',o,p]
    have r:(n' c:ZMod M)=(n c:ZMod M) - 1:=by
     simp only[n',↓reduceIte];rw[Nat.cast_sub hnc,Nat.cast_one]
    have s:(n' c':ZMod M)=(n c':ZMod M)+2:=by
     simp only[n',j.symm,↓reduceIte];push_cast;rfl
    rw[r] at u;rw[s] at w
    linear_combination -u - w+v+y+z+hs+h2c'
   have:=hA n' q t c' g;omega
  | succ d ih=>
   intro n c hcC hnc hl hs;rcases hpred c hcC with ⟨c',hc'C,h2c' ⟩;have f:c∈A:=hCA hcC;have g:c' ∈A:=hCA hc'C
   have j:c≠ c':=fun heq=>h0 ((show c' =0 by linear_combination h2c' +heq) ▸ g)
   let n':ZMod M→ℕ:=fun x=>if x=c then n c - 1 else if x=c' then n c' +2 else n x
   have h1:=Finset.add_sum_erase A n' f;have h2:=Finset.add_sum_erase A n f;have k:c' ∈A.erase c:=mem_erase.mpr ⟨j.symm,g⟩;have h3:=Finset.add_sum_erase (A.erase c) n' k;have h4:=Finset.add_sum_erase (A.erase c) n k;have l: ∑ x∈(A.erase c).erase c',n' x= ∑ x∈(A.erase c).erase c',n x:=
    sum_congr rfl fun x hx=>by
     have o:=(mem_erase.mp hx).1;have p:=(mem_erase.mp (mem_erase.mp hx).2).1;simp[n',o,p]
   have q: ∑ x∈A,n' x+(d+1)=#A:=by
    have r:n' c=n c - 1:=by simp[n']
    have s:n' c' =n c' +2:=by simp[n',j.symm]
    omega
   have t: ∑ x∈A,(n' x:ZMod M)*x= ∑ x∈A,x:=by
    have u:=Finset.add_sum_erase A (fun x=>(n' x:ZMod M)*x) f;have v:=Finset.add_sum_erase A (fun x=>(n x:ZMod M)*x) f;have w:=Finset.add_sum_erase (A.erase c) (fun x=>(n' x:ZMod M)*x) k;have y:=Finset.add_sum_erase (A.erase c) (fun x=>(n x:ZMod M)*x) k;have z: ∑ x∈(A.erase c).erase c',(n' x:ZMod M)*x= ∑ x∈(A.erase c).erase c',(n x:ZMod M)*x:=
     sum_congr rfl fun x hx=>by
      have o:=(mem_erase.mp hx).1;have p:=(mem_erase.mp (mem_erase.mp hx).2).1;simp[n',o,p]
    have r:(n' c:ZMod M)=(n c:ZMod M) - 1:=by
     simp only[n',↓reduceIte];rw[Nat.cast_sub hnc,Nat.cast_one]
    have s:(n' c':ZMod M)=(n c':ZMod M)+2:=by
     simp only[n',j.symm,↓reduceIte];push_cast;rfl
    rw[r] at u;rw[s] at w
    linear_combination -u - w+v+y+z+hs+h2c'
   exact ih n' c' hc'C (by dsimp[n'];rw[if_neg j.symm,if_pos rfl];omega) q t
 have ha: ∑ x∈A,m0 x=#A:=by
  by_contra j
  have hlt: ∑ x∈A,m0 x<#A:=by omega
  exact e (#A - ∑ x∈A,m0 x - 1) m0 c0 hc0C b (by omega) a
 have u:=hA m0 ha a;intro x hxA;have o:=u x hxA;dsimp[m0] at o;by_cases hb:x∈S
 · have:x∉A\S:=fun h=>(mem_sdiff.mp h).2 hb;simp only[this,↓reduceIte,add_zero] at o;simp[hb,o]
 · have:x∈A\S:=mem_sdiff.mpr ⟨hxA,hb⟩;simp only[this,↓reduceIte] at o;simp[hb];omega
lemma z50 {M:ℕ} {A C C':Finset (ZMod M)}
 (hA:IsValidMod A) (h0:(0:ZMod M)∉A) (hCA:C⊆A) (hC'A:C' ⊆A)
 (hdisj:Disjoint C C') (hC_ne:C.Nonempty) (hC'_ne:C'.Nonempty)
 (hC_sum: ∑ x∈C,x=0) (hC'_pred:∀ c∈C',∃ c' ∈C',2*c' =c):False:=by
 classical
 rcases hC'_ne with ⟨c0,hc0⟩
 have a: ∑ x∈A,(if x∈A\C then 1 else 0)+#C=#A:=by
  rw[Finset.sum_ite,sum_const,smul_eq_mul,mul_one,sum_const_zero,add_zero,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sdiff_subset,Finset.card_sdiff_of_subset hCA]
  have:=card_le_card hCA;omega
 have b: ∑ x∈A,((if x∈A\C then 1 else 0:ℕ):ZMod M)*x= ∑ x∈A,x:=by
  calc ∑ x∈A,((if x∈A\C then 1 else 0:ℕ):ZMod M)*x
      = ∑ x∈A\C,x:=by
        have:∀ x,((if x∈A\C then 1 else 0:ℕ):ZMod M)*x=if x∈A\C then x else 0:=fun x=>by split_ifs <;> simp
        simp_rw[this];rw[Finset.sum_ite,sum_const_zero,add_zero,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sdiff_subset]
    _ = ∑ x∈C,x+ ∑ x∈A\C,x:=by rw[hC_sum,zero_add]
    _ = ∑ x∈A,x:=by rw[add_comm];exact Finset.sum_sdiff hCA
 have e:∀ d,∀ (n:ZMod M→ℕ) (c:ZMod M),c∈C' →1≤ n c→
  (∀ z∈C,n z=0)→
  ∑ x∈A,n x+d=#A→
  ∑ x∈A,(n x:ZMod M)*x= ∑ x∈A,x→ False:=fun d=>by
  induction d with
  | zero=>
   intro n _ _ _ hzero hl hs;rcases hC_ne with ⟨z,hz⟩
   have:=hA n (by omega) hs z (hCA hz);have:=hzero z hz;omega
  | succ d ih=>
   intro n c hcC hnc hzero hl hs;rcases hC'_pred c hcC with ⟨c',hc'C,h2c' ⟩;have f:c∈A:=hC'A hcC;have g:c' ∈A:=hC'A hc'C
   have j:c≠ c':=fun heq=>h0 ((show c' =0 by linear_combination h2c' +heq) ▸ g)
   let n':ZMod M→ℕ:=fun x=>if x=c then n c - 1 else if x=c' then n c' +2 else n x
   have h1:=Finset.add_sum_erase A n' f;have h2:=Finset.add_sum_erase A n f;have k:c' ∈A.erase c:=mem_erase.mpr ⟨j.symm,g⟩;have h3:=Finset.add_sum_erase (A.erase c) n' k;have h4:=Finset.add_sum_erase (A.erase c) n k;have hrest: ∑ x∈(A.erase c).erase c',n' x= ∑ x∈(A.erase c).erase c',n x:=
    sum_congr rfl fun x hx=>by
     have l:=(mem_erase.mp hx).1;have m:=(mem_erase.mp (mem_erase.mp hx).2).1;simp[n',l,m]
   have o: ∑ x∈A,n' x+d=#A:=by
    have p:n' c=n c - 1:=by simp[n']
    have q:n' c' =n c' +2:=by simp[n',j.symm]
    omega
   have r: ∑ x∈A,(n' x:ZMod M)*x= ∑ x∈A,x:=by
    have s:=Finset.add_sum_erase A (fun x=>(n' x:ZMod M)*x) f;have t:=Finset.add_sum_erase A (fun x=>(n x:ZMod M)*x) f;have u:=Finset.add_sum_erase (A.erase c) (fun x=>(n' x:ZMod M)*x) k;have v:=Finset.add_sum_erase (A.erase c) (fun x=>(n x:ZMod M)*x) k;have w: ∑ x∈(A.erase c).erase c',(n' x:ZMod M)*x= ∑ x∈(A.erase c).erase c',(n x:ZMod M)*x:=
     sum_congr rfl fun x hx=>by
      have l:=(mem_erase.mp hx).1;have m:=(mem_erase.mp (mem_erase.mp hx).2).1;simp[n',l,m]
    have p:(n' c:ZMod M)=(n c:ZMod M) - 1:=by
     simp only[n',↓reduceIte];rw[Nat.cast_sub hnc,Nat.cast_one]
    have q:(n' c':ZMod M)=(n c':ZMod M)+2:=by
     simp only[n',j.symm,↓reduceIte];push_cast;rfl
    rw[p] at s;rw[q] at u
    linear_combination -s - u+t+v+w+hs+h2c'
   have y:∀ z∈C,n' z=0:=fun z hz=>by
    have hzc:z≠ c:=fun h=>disjoint_left.mp hdisj hz (h ▸ hcC);have hb:z≠ c':=fun h=>disjoint_left.mp hdisj hz (h ▸ hc'C);dsimp[n'];rw[if_neg hzc,if_neg hb];exact hzero z hz
   exact ih n' c' hc'C (by dsimp[n'];rw[if_neg j.symm,if_pos rfl];omega) y o r
 have hc:c0∈A\C:=mem_sdiff.mpr ⟨hC'A hc0,disjoint_right.mp hdisj hc0⟩
 exact e #C (fun x=>if x∈A\C then 1 else 0) c0 hc0 (by simp[hc])
  (fun z hz=>by simp[mem_sdiff,hz]) a b
lemma z51 {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 (h0:(0:ZMod M)∉A) (hM:M<2^#A)
 {g:ZMod M} {p:ℕ} (hp:4≤ p)
 (hcb:∀ k< p,(2^k:ZMod M)*g∈A)
 (hdist:∀ i j,i< p→ j< p→ i≠ j→(2^i:ZMod M)*g≠(2^j:ZMod M)*g)
 (hcyc:(2^p:ZMod M)*g=g) :
 (M=2^#A - 1∧addOrderOf g=M∧∀ x∈A,∃ k:ℕ,x=(2^k:ZMod M)*g)∨
 (M=2^#A - 2∧#A % 2=0∧addOrderOf g=2^(#A - 1) - 1∧(2^(#A - 1):ZMod M)*g=g∧∃ η∈A,2*η=0∧∀ x∈A,x≠η→∃ k:ℕ,x=(2^k:ZMod M)*g):=by
 classical
 let C:Finset (ZMod M):=(Finset.range p).image fun k=>(2^k:ZMod M)*g
 have e:C⊆A:=fun x hx=>by
  rcases mem_image.mp hx with ⟨k,hk,rfl⟩;exact hcb k (mem_range.mp hk)
 have l:Set.InjOn (fun k:ℕ=>(2^k:ZMod M)*g) (Finset.range p:Set ℕ):=
  fun i hi j hj heq=>by
   by_contra hne
   exact hdist i j (mem_range.mp hi) (mem_range.mp hj) hne heq
 have n:#C=p:=by rw[card_image_of_injOn l,card_range]
 have o:C.Nonempty:=card_pos.mp (by omega)
 have w:∀ c∈C,∃ c' ∈C,2*c' =c:=fun c hc=>by
  rcases mem_image.mp hc with ⟨k,hk,rfl⟩;have hkl:=mem_range.mp hk;by_cases hk0:k=0
  · subst hk0
    refine ⟨(2^(p - 1):ZMod M)*g,mem_image.mpr ⟨p - 1,mem_range.mpr (by omega),rfl⟩,?_⟩
    calc 2*((2^(p - 1):ZMod M)*g)=(2^((p - 1)+1):ZMod M)*g:=by rw[pow_succ'];ring
      _ = (2^p:ZMod M)*g:=by rw[show p - 1+1=p by omega]
      _ = (2^0:ZMod M)*g:=by rw[hcyc];simp
  · refine ⟨(2^(k - 1):ZMod M)*g,mem_image.mpr ⟨k - 1,mem_range.mpr (by omega),rfl⟩,?_⟩
    rw[← mul_assoc,← pow_succ',show k - 1+1=k by omega]
 have hg:∀ c∈C,2*c∈C:=fun c hc=>by
  rcases mem_image.mp hc with ⟨k,hk,rfl⟩;have hkl:=mem_range.mp hk;by_cases hgp:k+1=p
  · rw[← mul_assoc,← pow_succ',hgp,hcyc]
    exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩
  · rw[← mul_assoc,← pow_succ']
    exact mem_image.mpr ⟨k+1,mem_range.mpr (by omega),rfl⟩
 have hh: ∑ x∈C,x=0:=by
  have hl:C.image (fun x:ZMod M=>2*x)=C:=by
   ext y;constructor
   · intro hy;rcases mem_image.mp hy with ⟨x,hx,rfl⟩;exact hg x hx
   · intro hy;rcases w y hy with ⟨x,hx,rfl⟩;exact mem_image.mpr ⟨x,hx,rfl⟩
  have hn: ∑ x∈C,(2:ZMod M)*x= ∑ x∈C,x:=by
   rw[← sum_image (f:=fun y:ZMod M=>y) (fun x hx y hy h=>hinj (e hx) (e hy) h),hl]
  rw[← mul_sum] at hn;linear_combination hn
 let K:Finset (Finset (ZMod M)):=A.powerset.filter fun S=>¬ C⊆S
 let N:=2^#A
 let J:=2^(#A - p)
 have hp_le:p≤#A:=by have:=card_le_card e;rwa [n] at this
 have ho:N=2^p*J:=by dsimp[N,J];rw[← pow_add,show p+(#A - p)=#A by omega]
 have h16J_le:16*J≤ N:=by
  rw[ho]
  have hr:16≤2^p:=by
   calc 16=2^4:=by norm_num
     _≤2^p:=Nat.pow_le_pow_right (by norm_num) hp
  exact Nat.mul_le_mul_right J hr
 have ht:#K=N - J:=by
  have hw:(A.powerset.filter fun S=>C⊆S).card=J:=by
   refine (Finset.card_bij (fun S _ => S\C) ?_ ?_ ?_).trans (Finset.card_powerset (A\C) |>.trans (by rw[Finset.card_sdiff_of_subset e,n]))
   · intro S hS;have h:=mem_filter.mp hS;exact mem_powerset.mpr (Finset.sdiff_subset_sdiff (mem_powerset.mp h.1) Subset.rfl)
   · intro S1 h1 S2 h2 heq;have hc1:=(mem_filter.mp h1).2;have hc2:=(mem_filter.mp h2).2;rw[← Finset.sdiff_union_of_subset hc1,← Finset.sdiff_union_of_subset hc2,heq]
   · intro T hT;have hTE:=mem_powerset.mp hT;refine ⟨T∪C,mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hTE.trans sdiff_subset) e),subset_union_right⟩,?_⟩;ext x;constructor
     · intro hx;have h:=mem_sdiff.mp hx
       rcases mem_union.mp h.1 with hxT | hxC
       · exact hxT
       · exact absurd hxC h.2
     · intro hx;exact mem_sdiff.mpr ⟨Finset.mem_union_left C hx,(mem_sdiff.mp (hTE hx)).2⟩
  have had:=Finset.card_filter_add_card_filter_not (s:=A.powerset) (p:=fun S=>C⊆S);rw[Finset.card_powerset,hw] at had;dsimp[K,N];omega
 have hae:Set.InjOn (fun S:Finset (ZMod M)=> ∑ x∈S,x) (K:Set (Finset (ZMod M))):=by
  intro S hS T hT heq;have hSf:=mem_filter.mp hS;have hTf:=mem_filter.mp hT;have hSA:=mem_powerset.mp hSf.1;have hTA:=mem_powerset.mp hTf.1;by_cases hle:#T≤#S
  · have hu:=z4f hA h0 e w hSA hSf.2
     (m:=fun x=>if x∈T then 1 else 0)
     (by simpa[Finset.sum_ite,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hTA] using hle)
     (by simpa[ite_mul,Finset.sum_ite,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hTA] using heq.symm)
    ext x;constructor
    · intro hxS;have:=hu x (hSA hxS);simp[hxS] at this;exact this
    · intro hxT;have:=hu x (hTA hxT);simp[hxT] at this;exact this
  · have hu:=z4f hA h0 e w hTA hTf.2
     (m:=fun x=>if x∈S then 1 else 0)
     (by simpa[Finset.sum_ite,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hSA] using (by omega:#S≤#T))
     (by simpa[ite_mul,Finset.sum_ite,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hSA] using heq)
    ext x;constructor
    · intro hxS;have:=hu x (hSA hxS);simp[hxS] at this;exact this
    · intro hxT;have:=hu x (hTA hxT);simp[hxT] at this;exact this
 let B:Finset (ZMod M):=K.image fun S=> ∑ x∈S,x
 have haj:#B=N - J:=by rw[card_image_of_injOn hae,ht]
 have hJ_le_M:N - J≤ M:=by
  calc N - J=#B:=haj.symm
    _≤ Fintype.card (ZMod M):=Finset.card_le_univ _
    _ = M:=ZMod.card M
 let g0:=M - (N - J)
 have hg0_lt:g0< J:=by dsimp[g0];omega
 have hak:∀ b∈A,2*b∈A∨2*b=0:=by
  intro b hbA;by_contra hno;push Not at hno;rcases hno with ⟨hδA,hδ0⟩
  set δ:=2*b
  let defK:=K.filter fun S=> ∑ x∈S,x+δ∈B
  let undefK:=K.filter fun S=> ∑ x∈S,x+δ∉B
  let h:=#undefK
  have hh_le_g0:h≤ g0:=by
   have hal:Set.InjOn (fun S:Finset (ZMod M)=> ∑ x∈S,x+δ) (undefK:Set _):=
    fun S1 h1 S2 h2 heq=>hae (mem_filter.mp h1).1 (mem_filter.mp h2).1 (add_right_cancel heq)
   have hsub:undefK.image (fun S=> ∑ x∈S,x+δ)⊆Finset.univ\B:=fun y hy=>by
    rcases mem_image.mp hy with ⟨S,hS,rfl⟩;exact mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hS).2⟩
   calc h=#(undefK.image fun S=> ∑ x∈S,x+δ):=(card_image_of_injOn hal).symm
     _≤#(Finset.univ\B):=card_le_card hsub
     _ = M - #B:=by rw[Finset.card_sdiff_of_subset (subset_univ B),card_univ,ZMod.card M]
     _ = g0:=by rw[haj]
  have han:∀ S∈defK,∃ T∈K,∑ x∈T,x= ∑ x∈S,x+δ:=fun S hS=>
   mem_image.mp (mem_filter.mp hS).2
  let F:Finset (ZMod M)→ Finset (ZMod M):=fun S=>
   if hS:S∈defK then (han S hS).choose else ∅
  have hao:∀ S∈defK,F S∈K:=fun S hS=>by dsimp[F];rw[dif_pos hS];exact (han S hS).choose_spec.1
  have hap:∀ S∈defK,∑ x∈F S,x= ∑ x∈S,x+δ:=fun S hS=>by
   dsimp[F];rw[dif_pos hS];exact (han S hS).choose_spec.2
  have haq:∀ S∈defK,(#(F S):ℤ) - #S≤1:=fun S hS=>by
   by_contra hgt
   have h2le:#S+2≤#(F S):=by omega
   have hFK:=mem_filter.mp (hao S hS);have hSA:=mem_powerset.mp (mem_filter.mp (mem_filter.mp hS).1).1
   let m:ZMod M→ℕ:=fun x=>(if x∈S then 1 else 0)+(if x=b then 2 else 0)
   have hu:=z4f hA h0 e w (mem_powerset.mp hFK.1) hFK.2 (m:=m)
    (by
     have h1: ∑ x∈A,(if x∈S then 1 else 0)=#S:=by
      simp[Finset.sum_ite,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hSA]
     have h2: ∑ x∈A,(if x=b then 2 else 0)=2:=by simp[hbA]
     rw[show ∑ x∈A,m x= ∑ x∈A,(if x∈S then 1 else 0)+ ∑ x∈A,(if x=b then 2 else 0) from sum_add_distrib,h1,h2];omega)
    (by
     have h1: ∑ x∈A,(if x∈S then (1:ZMod M) else 0)*x= ∑ x∈S,x:=by
      simp[ite_mul,Finset.sum_ite,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hSA]
     have h2: ∑ x∈A,(if x=b then (2:ZMod M) else 0)*x=δ:=by simp[ite_mul,hbA,δ]
     have: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈A,(if x∈S then (1:ZMod M) else 0)*x+ ∑ x∈A,(if x=b then (2:ZMod M) else 0)*x:=by
      rw[← sum_add_distrib];exact sum_congr rfl fun x _ => by dsimp[m];push_cast;ring
     rw[this,h1,h2,hap S hS])
   have hmb:=hu b hbA;dsimp[m] at hmb;simp only[↓reduceIte] at hmb;split_ifs at hmb <;> omega
  have hat:∀ S∈defK,(S\F S).Nonempty:=fun S hS=>by
   by_contra hgx;rw[Finset.not_nonempty_iff_eq_empty,sdiff_eq_empty_iff_subset] at hgx
   have hcard_le:=card_le_card hgx;have hd:=haq S hS;by_cases heq:#(F S)=#S
   · have hST:=eq_of_subset_of_card_le hgx heq.le
     have:=hap S hS;rw[← hST] at this;exact hδ0 (by linear_combination -this)
   · have h1:#(F S\S)=1:=by rw[Finset.card_sdiff_of_subset hgx];omega
     rcases card_eq_one.mp h1 with ⟨y,hy⟩;have hyA:y∈A:=mem_powerset.mp (mem_filter.mp (hao S hS)).1
      ((mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).1)
     have haw:y=δ:=by
      have hs:=hap S hS;rw[← Finset.sum_sdiff hgx,hy,sum_singleton] at hs
      linear_combination hs
     exact hδA (haw ▸ hyA)
  have hax:∀ S∈defK,∀ i∈S\F S,
   S.erase i∈defK→(#(F S):ℤ) - #S<(#(F (S.erase i)):ℤ) - #(S.erase i):=by
   intro S hS i hi hdl
   by_contra hle;push Not at hle
   have hiS:=(mem_sdiff.mp hi).1;have hiFS:=(mem_sdiff.mp hi).2;have hSA:=mem_powerset.mp (mem_filter.mp (mem_filter.mp hS).1).1;have hRcard:#(S.erase i)=#S - 1:=card_erase_of_mem hiS
   have hR_le:#(F (S.erase i))+1≤#(F S):=by
    have:=card_pos.mpr ⟨i,hiS⟩;omega
   have hFK:=mem_filter.mp (hao S hS);have hba:=mem_powerset.mp (mem_filter.mp (hao (S.erase i) hdl)).1
   let m:ZMod M→ℕ:=fun x=>(if x∈F (S.erase i) then 1 else 0)+(if x=i then 1 else 0)
   have hu:=z4f hA h0 e w (mem_powerset.mp hFK.1) hFK.2 (m:=m)
    (by
     have h1: ∑ x∈A,(if x∈F (S.erase i) then 1 else 0)=#(F (S.erase i)):=by
      simp[Finset.sum_ite,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hba]
     have h2: ∑ x∈A,(if x=i then 1 else 0)=1:=by simp[hSA hiS]
     rw[show ∑ x∈A,m x= ∑ x∈A,(if x∈F (S.erase i) then 1 else 0)+ ∑ x∈A,(if x=i then 1 else 0) from sum_add_distrib,h1,h2];omega)
    (by
     have h1: ∑ x∈A,(if x∈F (S.erase i) then (1:ZMod M) else 0)*x= ∑ x∈F (S.erase i),x:=by
      simp[ite_mul,Finset.sum_ite,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hba]
     have h2: ∑ x∈A,(if x=i then (1:ZMod M) else 0)*x=i:=by simp[ite_mul,hSA hiS]
     have: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈A,(if x∈F (S.erase i) then (1:ZMod M) else 0)*x+ ∑ x∈A,(if x=i then (1:ZMod M) else 0)*x:=by
      rw[← sum_add_distrib];exact sum_congr rfl fun x _ => by dsimp[m];push_cast;ring
     rw[this,h1,h2,hap (S.erase i) hdl,hap S hS];have hs:=Finset.add_sum_erase S (fun x=>x) hiS
     linear_combination hs)
   have hmi:=hu i (hSA hiS);dsimp[m] at hmi;simp[hiFS] at hmi
  have hbc:∀ (R:Finset (ZMod M)) (i j:ZMod M),i≠ j→ i∉R→ j∉R→
   insert i R∈defK→ insert j R∈defK→
   i∉F (insert i R)→ j∉F (insert j R)→
   (#(F (insert i R)):ℤ) - #(insert i R)=(#(F (insert j R)):ℤ) - #(insert j R)→
   j∈F (insert i R):=by
   intro R i j hij hiR hjR hiD hjD _hiDel hjDel hdeq
   by_contra hnot
   have hiA:=mem_powerset.mp (mem_filter.mp (mem_filter.mp hiD).1).1 (Finset.mem_insert_self i R);have hjA:=mem_powerset.mp (mem_filter.mp (mem_filter.mp hjD).1).1 (Finset.mem_insert_self j R);have hFiA:=mem_powerset.mp (mem_filter.mp (hao (insert i R) hiD)).1;have hbg:=mem_powerset.mp (mem_filter.mp (hao (insert j R) hjD)).1
   have hcard_eq:#(F (insert i R))=#(F (insert j R)):=by
    rw[card_insert_of_notMem hiR,card_insert_of_notMem hjR] at hdeq;omega
   have hbh: ∑ x∈F (insert i R),x+j= ∑ x∈F (insert j R),x+i:=by
    rw[hap _ hiD,hap _ hjD,sum_insert hiR,sum_insert hjR];ring
   let U:=insert j (F (insert i R))
   have hUA:U⊆A:=Finset.insert_subset hjA hFiA;have hUcard:#U=#(F (insert i R))+1:=card_insert_of_notMem hnot
   let m:ZMod M→ℕ:=fun x=>
    (if x∈F (insert j R) then 1 else 0)+(if x=i then 1 else 0)+(if x∈A\U then 1 else 0)
   have hmc: ∑ x∈A,m x=#A:=by
    have h1: ∑ x∈A,(if x∈F (insert j R) then 1 else 0)=#(F (insert j R)):=by
     rw[Finset.sum_ite,sum_const,smul_eq_mul,mul_one,sum_const_zero,add_zero,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hbg]
    have h2: ∑ x∈A,(if x=i then 1 else 0)=1:=by simp[hiA]
    have h3: ∑ x∈A,(if x∈A\U then 1 else 0)=#(A\U):=by
     rw[Finset.sum_ite,sum_const,smul_eq_mul,mul_one,sum_const_zero,add_zero,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sdiff_subset]
    rw[show ∑ x∈A,m x= ∑ x∈A,(if x∈F (insert j R) then 1 else 0)+ ∑ x∈A,(if x=i then 1 else 0)+ ∑ x∈A,(if x∈A\U then 1 else 0) by
     simp only[m,sum_add_distrib],h1,h2,h3,Finset.card_sdiff_of_subset hUA]
    have:=card_le_card hUA;omega
   have hms: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈A,x:=by
    have h1: ∑ x∈A,(if x∈F (insert j R) then (1:ZMod M) else 0)*x= ∑ x∈F (insert j R),x:=by
     have:∀ x,(if x∈F (insert j R) then (1:ZMod M) else 0)*x=if x∈F (insert j R) then x else 0:=fun x=>by split_ifs <;> simp
     simp_rw[this];rw[Finset.sum_ite,sum_const_zero,add_zero,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hbg]
    have h2: ∑ x∈A,(if x=i then (1:ZMod M) else 0)*x=i:=by simp[ite_mul,hiA]
    have h3: ∑ x∈A,(if x∈A\U then (1:ZMod M) else 0)*x= ∑ x∈A\U,x:=by
     have:∀ x,(if x∈A\U then (1:ZMod M) else 0)*x=if x∈A\U then x else 0:=fun x=>by split_ifs <;> simp
     simp_rw[this];rw[Finset.sum_ite,sum_const_zero,add_zero,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sdiff_subset]
    calc ∑ x∈A,(m x:ZMod M)*x
        = ∑ x∈A,(if x∈F (insert j R) then (1:ZMod M) else 0)*x+
          ∑ x∈A,(if x=i then (1:ZMod M) else 0)*x+
          ∑ x∈A,(if x∈A\U then (1:ZMod M) else 0)*x:=by
            rw[← sum_add_distrib,← sum_add_distrib]
            exact sum_congr rfl fun x _ => by dsimp[m];push_cast;ring
      _ = ∑ x∈F (insert j R),x+i+ ∑ x∈A\U,x:=by rw[h1,h2,h3]
      _ = (∑ x∈F (insert i R),x+j)+ ∑ x∈A\U,x:=by rw[← hbh]
      _ = ∑ x∈U,x+ ∑ x∈A\U,x:=by rw[sum_insert hnot];ring
      _ = ∑ x∈A,x:=by rw[add_comm];exact Finset.sum_sdiff hUA
   have hmj:=hA m hmc hms j hjA;have hjnU:j∉A\U:=fun h=>(mem_sdiff.mp h).2 (Finset.mem_insert_self j _);dsimp[m] at hmj;simp[hjDel,hij.symm,hjnU] at hmj
  let D1:=defK.filter fun S=>(#(F S):ℤ) - #S=1
  let D0:=defK.filter fun S=>(#(F S):ℤ) - #S=0
  let Dneg:=defK.filter fun S=>(#(F S):ℤ) - #S<0
  have hbn:∀ (d:ℤ) (Tset:Finset (Finset (ZMod M))),(d=0∨d=1)→
   (∀ S∈defK,(#(F S):ℤ) - #S=d→∀ i∈S\F S,S.erase i∈Tset)→
   (defK.filter fun S=>(#(F S):ℤ) - #S=d).card≤2*#Tset:=by
   intro d Tset hd hsend
   let Dd:=defK.filter fun S=>(#(F S):ℤ) - #S=d
   have hbo: ∑ R∈Tset,∑ i∈(A\R).filter (fun i=>insert i R∈Dd∧i∉F (insert i R)),
    (1:ℚ) / (#(insert i R\F (insert i R)):ℚ)=(#Dd:ℚ):=by
    have h1: ∑ R∈Tset,∑ i∈(A\R).filter (fun i=>insert i R∈Dd∧i∉F (insert i R)),
     (1:ℚ) / (#(insert i R\F (insert i R)):ℚ)=
     ∑ S∈Dd,∑ _i∈S\F S,(1:ℚ) / (#(S\F S):ℚ):=by
     rw[← sum_sigma (s:=Tset) (f:=fun q:(_:Finset (ZMod M))×ZMod M=>(1:ℚ) / (#(insert q.2 q.1\F (insert q.2 q.1)):ℚ)),
      ← sum_sigma (s:=Dd) (f:=fun p:(_:Finset (ZMod M))×ZMod M=>(1:ℚ) / (#(p.1\F p.1):ℚ))]
     refine sum_nbij' (fun q=>⟨insert q.2 q.1,q.2⟩) (fun p=>⟨p.1.erase p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
     · intro ⟨R,i⟩ hq;have hf:=mem_filter.mp (mem_sigma.mp hq).2;exact mem_sigma.mpr ⟨hf.2.1,mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,hf.2.2⟩⟩
     · intro ⟨S,i⟩ hp
       have hSD:=(mem_sigma.mp hp).1;have hi:=mem_sdiff.mp (mem_sigma.mp hp).2;have hSf:=mem_filter.mp hSD;have hSA:=mem_powerset.mp (mem_filter.mp (mem_filter.mp hSf.1).1).1;exact mem_sigma.mpr ⟨hsend S hSf.1 hSf.2 i (mem_sdiff.mpr hi),
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨hSA hi.1,Finset.notMem_erase _ _⟩,
         by rw[insert_erase hi.1];exact hSD,by rw[insert_erase hi.1];exact hi.2⟩⟩
     · intro ⟨R,i⟩ hq;exact Sigma.ext (erase_insert (mem_sdiff.mp (mem_filter.mp (mem_sigma.mp hq).2).1).2) (heq_of_eq rfl)
     · intro ⟨S,i⟩ hp;exact Sigma.ext (insert_erase (mem_sdiff.mp (mem_sigma.mp hp).2).1) (heq_of_eq rfl)
     · intro _ _;rfl
    rw[h1]
    calc ∑ S∈Dd,∑ _i∈S\F S,(1:ℚ) / (#(S\F S):ℚ)
        = ∑ _S∈Dd,(1:ℚ):=sum_congr rfl fun S hS=>by
          have hne:=hat S (mem_filter.mp hS).1
          rw[sum_const,nsmul_eq_mul,mul_one_div_cancel (by exact_mod_cast (card_pos.mpr hne).ne')]
      _ = (#Dd:ℚ):=by simp
   have hbr:∀ R∈Tset,∑ i∈(A\R).filter (fun i=>insert i R∈Dd∧i∉F (insert i R)),
    (1:ℚ) / (#(insert i R\F (insert i R)):ℚ)≤2:=fun R _ => by
    set I:=(A\R).filter fun i=>insert i R∈Dd∧i∉F (insert i R)
    have hbs:∀ i∈I,(#I:ℤ) - 1 - d≤(#(insert i R\F (insert i R)):ℤ):=fun i hi=>by
     have hf:=mem_filter.mp hi;have hiR:=(mem_sdiff.mp hf.1).2;have hiD:=(mem_filter.mp hf.2.1).1;have hid:=(mem_filter.mp hf.2.1).2
     have hbv:I.erase i⊆F (insert i R)\insert i R:=fun j hj=>by
      have hji:=(mem_erase.mp hj).1;have hjI:=(mem_erase.mp hj).2;have hfj:=mem_filter.mp hjI;have hjR:=(mem_sdiff.mp hfj.1).2;have hjD:=(mem_filter.mp hfj.2.1).1;have hjd:=(mem_filter.mp hfj.2.1).2
      have hcb:=hbc R i j hji.symm hiR hjR hiD hjD hf.2.2 hfj.2.2 (by omega)
      exact mem_sdiff.mpr ⟨hcb,by simp[hjR,hji]⟩
     have hc1:=card_le_card hbv;have hce:#(I.erase i)=#I - 1:=card_erase_of_mem hi;have h2:=Finset.card_sdiff_add_card_inter (F (insert i R)) (insert i R);have h3:=Finset.card_sdiff_add_card_inter (insert i R) (F (insert i R));rw[inter_comm] at h3;have hci:#(insert i R)=#R+1:=card_insert_of_notMem hiR;have hcc:1≤#I:=card_pos.mpr ⟨i,hi⟩;omega
    by_cases hk2:#I≤2
    · calc ∑ i∈I,(1:ℚ) / (#(insert i R\F (insert i R)):ℚ)
          ≤ ∑ _i∈I,(1:ℚ):=sum_le_sum fun i hi=>by
            have hp:(1:ℚ)≤#(insert i R\F (insert i R)):=by
              exact_mod_cast card_pos.mpr ⟨i,mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,(mem_filter.mp hi).2.2⟩⟩
            exact div_le_self (by norm_num) hp
        _ = (#I:ℚ):=by simp
        _≤2:=by exact_mod_cast hk2
    · by_cases hbig:4≤#I∨d=0
      · calc ∑ i∈I,(1:ℚ) / (#(insert i R\F (insert i R)):ℚ)
            ≤ ∑ _i∈I,(2:ℚ) / (#I:ℚ):=sum_le_sum fun i hi=>by
              have h1:=hbs i hi
              have h2:(#I:ℚ)≤2*(#(insert i R\F (insert i R)):ℚ):=by
                have:(#I:ℤ)≤2*(#(insert i R\F (insert i R)):ℤ):=by rcases hbig with h4 | hd0 <;> rcases hd with rfl | rfl <;> omega
                exact_mod_cast this
              have hIp:(0:ℚ)<#I:=by exact_mod_cast (by omega:0<#I)
              have hpp:(0:ℚ)<#(insert i R\F (insert i R)):=by
                exact_mod_cast card_pos.mpr ⟨i,mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,(mem_filter.mp hi).2.2⟩⟩
              rw[div_le_div_iff₀ hpp hIp];linarith
          _ = 2:=by
              rw[sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast (by omega:#I≠0))]
      ·
       have h3:#I=3:=by omega
       have hd1:d=1:=by omega
       have hch:∀ i1∈I,∀ i2∈I,i1≠ i2→
        #(insert i1 R\F (insert i1 R))=1→#(insert i2 R\F (insert i2 R))=1→ False:=by
        intro i1 hi1 i2 hi2 hne hp1 hp2;have hcj:∀ u∈I,#(insert u R\F (insert u R))=1→
         ∑ x∈F (insert u R),x= ∑ x∈I,x+ ∑ x∈R,x - u:=by
         intro u hu hpu;have hf:=mem_filter.mp hu;have huR:=(mem_sdiff.mp hf.1).2;have huD:=(mem_filter.mp hf.2.1).1;have hud:=(mem_filter.mp hf.2.1).2
         have hIu:I.erase u⊆F (insert u R):=fun j hj=>by
          have hju:=(mem_erase.mp hj).1;have hjI:=(mem_erase.mp hj).2;have hfj:=mem_filter.mp hjI;exact hbc R u j hju.symm huR (mem_sdiff.mp hfj.1).2 huD (mem_filter.mp hfj.2.1).1
           hf.2.2 hfj.2.2 (by have:=(mem_filter.mp hfj.2.1).2;omega)
         have hRu:R⊆F (insert u R):=by
          have hcq:insert u R\F (insert u R)={u}:=by
           have hmu:u∈insert u R\F (insert u R):=mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,hf.2.2⟩;rcases card_eq_one.mp hpu with ⟨z,hz⟩
           have:u=z:=by rw[hz,mem_singleton] at hmu;exact hmu
           exact hz.trans (by rw[this])
          intro x hxR;by_contra hnx
          have:x∈insert u R\F (insert u R):=mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hxR,hnx⟩
          rw[hcq,mem_singleton] at this;exact huR (this ▸ hxR)
         have hcs:Disjoint R (I.erase u):=disjoint_right.mpr fun j hj=>
          (mem_sdiff.mp (mem_filter.mp (mem_erase.mp hj).2).1).2
         have hct:R∪I.erase u⊆F (insert u R):=union_subset hRu hIu
         have hcu:#(R∪I.erase u)=#(F (insert u R)):=by
          rw[card_union_of_disjoint hcs,card_erase_of_mem hu,h3];rw[card_insert_of_notMem huR] at hud;omega
         have hcv:R∪I.erase u=F (insert u R):=eq_of_subset_of_card_le hct hcu.ge;rw[← hcv,sum_union hcs];have hsI:=Finset.add_sum_erase I (fun x=>x) hu
         linear_combination hsI
        have h1:=hcj i1 hi1 hp1;have h2:=hcj i2 hi2 hp2;have hf1:=mem_filter.mp hi1;have hf2:=mem_filter.mp hi2;have h1s:=hap _ (mem_filter.mp hf1.2.1).1;have hn:=hap _ (mem_filter.mp hf2.2.1).1;rw[sum_insert (mem_sdiff.mp hf1.1).2] at h1s;rw[sum_insert (mem_sdiff.mp hf2.1).2] at hn
        have hda:2*i1=2*i2:=by linear_combination h1 - h1s - (h2 - hn)
        exact hne (hinj (mem_sdiff.mp hf1.1).1 (mem_sdiff.mp hf2.1).1 hda)
       have hdb: ∑ i∈I,(1:ℚ) / (#(insert i R\F (insert i R)):ℚ)≤2:=by
        by_cases hgu:∃ u∈I,#(insert u R\F (insert u R))=1
        · rcases hgu with ⟨u,hu,hpu⟩
          have hdc:∀ v∈I.erase u,2≤#(insert v R\F (insert v R)):=fun v hv=>by
           have hne:v≠ u:=(mem_erase.mp hv).1;have hvI:v∈I:=(mem_erase.mp hv).2;have hcc:1≤#(insert v R\F (insert v R)):=
            Finset.one_le_card.mpr ⟨v,mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,(mem_filter.mp hvI).2.2⟩⟩
           have hde:#(insert v R\F (insert v R))≠1:=
            fun h1=>hch u hu v hvI hne.symm hpu h1
           exact Nat.lt_of_le_of_ne hcc hde.symm
          rw[← Finset.add_sum_erase I _ hu,hpu]
          calc (1:ℚ) / (1:ℕ)+ ∑ v∈I.erase u,(1:ℚ) / (#(insert v R\F (insert v R)):ℚ)
              ≤1+ ∑ _v∈I.erase u,(1 / 2:ℚ):=by
                have hsum_v: ∑ v∈I.erase u,(1:ℚ) / (#(insert v R\F (insert v R)):ℚ)≤
                    ∑ _v∈I.erase u,(1 / 2:ℚ):=
                  sum_le_sum fun v hv=>by
                    have h2v:(2:ℚ)≤(#(insert v R\F (insert v R)):ℚ):=by exact_mod_cast hdc v hv
                    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2v
                have h1eq:(1:ℚ) / (1:ℕ)=1:=by norm_num
                linarith
            _ = 2:=by rw[sum_const,card_erase_of_mem hu,h3];norm_num
        · push Not at hgu
          calc ∑ i∈I,(1:ℚ) / (#(insert i R\F (insert i R)):ℚ)
              ≤ ∑ _i∈I,(1 / 2:ℚ):=sum_le_sum fun i hi=>by
                have hcc:1≤#(insert i R\F (insert i R)):=
                  Finset.one_le_card.mpr ⟨i,mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,(mem_filter.mp hi).2.2⟩⟩
                have hde:#(insert i R\F (insert i R))≠1:=hgu i hi;have hdg:2≤#(insert i R\F (insert i R)):=Nat.lt_of_le_of_ne hcc hde.symm
                have h2i:(2:ℚ)≤(#(insert i R\F (insert i R)):ℚ):=by exact_mod_cast hdg
                exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2i
            _ = 3 / 2:=by rw[sum_const,h3];norm_num
            _≤2:=by norm_num
       exact hdb
   have htot:=sum_le_sum hbr;rw[hbo,sum_const,nsmul_eq_mul] at htot;change #Dd≤2*#Tset
   exact_mod_cast (by linarith:(#Dd:ℚ)≤2*#Tset)
  have hN1_le:#D1≤2*h:=hbn 1 undefK (Or.inr rfl) fun S hS hd1 i hi=>by
   have hiS:=(mem_sdiff.mp hi).1;have hRK:S.erase i∈K:=mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp (mem_filter.mp (mem_filter.mp hS).1).1)),
     fun hC=>(mem_filter.mp (mem_filter.mp hS).1).2 (hC.trans (erase_subset _ _))⟩
   refine mem_filter.mpr ⟨hRK,fun hB=>?_⟩;have hlt:=hax S hS i hi (mem_filter.mpr ⟨hRK,hB⟩)
   have:=haq (S.erase i) (mem_filter.mpr ⟨hRK,hB⟩);omega
  have hN0_le:#D0≤2*(h+#D1):=by
   have hc:=hbn 0 (undefK∪D1) (Or.inl rfl) fun S hS hd0 i hi=>by
    have hiS:=(mem_sdiff.mp hi).1;have hRK:S.erase i∈K:=mem_filter.mpr
     ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp (mem_filter.mp (mem_filter.mp hS).1).1)),
      fun hC=>(mem_filter.mp (mem_filter.mp hS).1).2 (hC.trans (erase_subset _ _))⟩
    by_cases hB: ∑ x∈S.erase i,x+δ∈B
    · have hdl:S.erase i∈defK:=mem_filter.mpr ⟨hRK,hB⟩;have hlt:=hax S hS i hi hdl;have hle:=haq (S.erase i) hdl
      exact Finset.mem_union_right _ (mem_filter.mpr ⟨hdl,by omega⟩)
    · exact Finset.mem_union_left _ (mem_filter.mpr ⟨hRK,hB⟩)
   exact hc.trans (Nat.mul_le_mul_left 2 (card_union_le _ _))
  let H:AddSubgroup (ZMod M):=AddSubgroup.closure (A:Set (ZMod M))
  have hdn:∀ x∈H,∃ k:ℕ,∃ m:ZMod M→ℕ,∑ a∈A,m a=k∧ ∑ a∈A,(m a:ZMod M)*a=x:=by
   intro x hx;refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
   · intro a ha;have haA:a∈A:=ha
     refine ⟨1,fun y=>if y=a then 1 else 0,by simp[haA],by simp[ite_mul,haA]⟩
   · exact ⟨0,fun _ => 0,by simp,by simp⟩
   · intro y z _ _ ⟨k1,m1,h1c,h1s⟩ ⟨k2,m2,h2c,hn⟩
     refine ⟨k1+k2,fun a=>m1 a+m2 a,by rw[sum_add_distrib,h1c,h2c],?_⟩
     calc ∑ a∈A,((m1 a+m2 a:ℕ):ZMod M)*a
         = ∑ a∈A,(m1 a:ZMod M)*a+ ∑ a∈A,(m2 a:ZMod M)*a:=by
           rw[← sum_add_distrib];exact sum_congr rfl fun a _ => by push_cast;ring
       _ = y+z:=by rw[h1s,hn]
   · intro y _ ⟨k,m,hc,hs⟩
     refine ⟨k*(M - 1),fun a=>m a*(M - 1),by rw[← sum_mul,hc],?_⟩
     have hM1:((M - 1:ℕ):ZMod M)=-1:=by
      have:1≤ M:=NeZero.pos M;rw[Nat.cast_sub this];simp
     calc ∑ a∈A,((m a*(M - 1):ℕ):ZMod M)*a
         =((M - 1:ℕ):ZMod M)* ∑ a∈A,(m a:ZMod M)*a:=by
           rw[mul_sum];exact sum_congr rfl fun a _ => by push_cast;ring
       _ = -y:=by rw[hM1,hs];ring
  let lenH:ZMod M→ℕ:=fun x=>
   if hx:x∈H then Nat.find (hdn x hx) else 0
  have hdq:∀ x∈H,∀ (m:ZMod M→ℕ),∑ a∈A,(m a:ZMod M)*a=x→ lenH x≤ ∑ a∈A,m a:=by
   intro x hx m hs;dsimp[lenH];rw[dif_pos hx];exact Nat.find_min' (hdn x hx) ⟨m,rfl,hs⟩
  have hdr:∀ x∈H,(lenH (x+δ):ℤ) - lenH x≤2:=fun x hx=>by
   have hδH:δ∈H:=by
    have hbH:b∈H:=AddSubgroup.subset_closure hbA;simpa[δ,two_mul] using H.add_mem hbH hbH
   have hxδH:x+δ∈H:=H.add_mem hx hδH;rcases Nat.find_spec (hdn x hx) with ⟨m,hmc,hms⟩
   have hm_le:=hdq (x+δ) hxδH (fun a=>m a+if a=b then 2 else 0) (by
    calc ∑ a∈A,((m a+if a=b then 2 else 0:ℕ):ZMod M)*a
        = ∑ a∈A,(m a:ZMod M)*a+ ∑ a∈A,(if a=b then (2:ZMod M) else 0)*a:=by
          rw[← sum_add_distrib];exact sum_congr rfl fun a _ => by push_cast;ring
      _ = x+δ:=by rw[hms];simp[ite_mul,hbA,δ])
   have hsum_m: ∑ a∈A,(m a+if a=b then 2 else 0)=lenH x+2:=by
    rw[sum_add_distrib,hmc];simp[hbA,lenH,dif_pos hx]
   omega
  have hdt:∀ S∈K,lenH (∑ x∈S,x)=#S:=fun S hS=>by
   have hSf:=mem_filter.mp hS;have hSA:=mem_powerset.mp hSf.1;have hsH: ∑ x∈S,x∈H:=H.sum_mem fun x hx=>AddSubgroup.subset_closure (hSA hx);apply le_antisymm
   · exact (hdq _ hsH (fun a=>if a∈S then 1 else 0)
      (by simp[ite_mul,Finset.sum_ite,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hSA])).trans
      (by simp[Finset.sum_ite,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hSA])
   · by_contra hlt
     rcases Nat.find_spec (hdn _ hsH) with ⟨m,hmc,hms⟩
     have hdv: ∑ a∈A,m a≤#S:=by dsimp[lenH] at hlt;rw[dif_pos hsH] at hlt;omega
     have hu:=z4f hA h0 e w hSA hSf.2 hdv hms
     have heq_m: ∑ a∈A,m a=#S:=by
      calc ∑ a∈A,m a= ∑ a∈A,(if a∈S then 1 else 0):=sum_congr rfl hu
        _ = #S:=by simp[Finset.sum_ite,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hSA]
     dsimp[lenH] at hlt;rw[dif_pos hsH] at hlt;omega
  let Hfin:Finset (ZMod M):=Finset.univ.filter fun x=>x∈H
  have hδH:δ∈H:=by
   have hbH:b∈H:=AddSubgroup.subset_closure hbA;simpa[δ,two_mul] using H.add_mem hbH hbH
  have hdw: ∑ x∈Hfin,((lenH (x+δ):ℤ) - lenH x)=0:=by
   rw[sum_sub_distrib]
   have hl:Hfin.image (fun x=>x+δ)=Hfin:=by
    ext y;simp only[Hfin,mem_image,mem_filter,mem_univ,true_and];exact ⟨fun ⟨x,hx,hxy⟩=>hxy ▸ H.add_mem hx hδH,
     fun hy=>⟨y - δ,H.sub_mem hy hδH,sub_add_cancel y δ⟩⟩
   have h1: ∑ x∈Hfin,(lenH (x+δ):ℤ)= ∑ y∈Hfin,(lenH y:ℤ):=by
    rw[← sum_image (f:=fun y:ZMod M=>(lenH y:ℤ)) (fun x _ y _ h=>add_right_cancel h),hl]
   rw[h1,sub_self]
  have hBH:B⊆Hfin:=fun y hy=>by
   rcases mem_image.mp hy with ⟨S,hS,rfl⟩;exact mem_filter.mpr ⟨mem_univ _,
    H.sum_mem fun x hx=>AddSubgroup.subset_closure (mem_powerset.mp (mem_filter.mp hS).1 hx)⟩
  have hNneg_le:#Dneg≤#D1+2*(g0+h):=by
   let bOf:Finset (ZMod M)→ℤ:=fun S=>(lenH (∑ x∈S,x+δ):ℤ) - lenH (∑ x∈S,x)
   have hdy: ∑ x∈Hfin,((lenH (x+δ):ℤ) - lenH x)=
    ∑ S∈K,bOf S+ ∑ x∈Hfin\B,((lenH (x+δ):ℤ) - lenH x):=by
    rw[← Finset.sum_sdiff hBH,add_comm];congr 1;exact sum_image (g:=fun S:Finset (ZMod M)=> ∑ x∈S,x) (f:=fun x:ZMod M=>(lenH (x+δ):ℤ) - lenH x) hae
   have hdz: ∑ S∈K,bOf S=
    ∑ S∈D1,bOf S+ ∑ S∈D0,bOf S+ ∑ S∈Dneg,bOf S+ ∑ S∈undefK,bOf S:=by
    have hp1:K=defK∪undefK:=by ext S;simp[defK,undefK];tauto
    have hd1:Disjoint defK undefK:=Finset.disjoint_filter.mpr fun _ _ h1 h2=>h2 h1
    have hp2:defK=D1∪D0∪Dneg:=by
     ext S;simp only[D1,D0,Dneg,mem_union,mem_filter]
     constructor
     · intro hS;have:=haq S hS;by_cases h1:(#(F S):ℤ) - #S=1
       · left;left;exact ⟨hS,h1⟩
       · by_cases h0':(#(F S):ℤ) - #S=0
         · left;right;exact ⟨hS,h0' ⟩
         · right;exact ⟨hS,by omega⟩
     · rintro ((⟨hS,_⟩ | ⟨hS,_⟩) | ⟨hS,_⟩) <;> exact hS
    have hec:Disjoint D1 D0:=Finset.disjoint_filter.mpr fun _ _ h1 h2=>by omega
    have hed:Disjoint (D1∪D0) Dneg:=disjoint_left.mpr fun S hS hSn=>by
     have:=(mem_filter.mp hSn).2
     rcases mem_union.mp hS with h | h <;> (have:=(mem_filter.mp h).2;omega)
    rw[hp1,sum_union hd1,hp2,sum_union hed,sum_union hec]
   have hee: ∑ S∈D1,bOf S=(#D1:ℤ):=by
    calc ∑ S∈D1,bOf S= ∑ _S∈D1,(1:ℤ):=sum_congr rfl fun S hS=>by
          have hSf:=mem_filter.mp hS;dsimp[bOf];rw[← hap S hSf.1,hdt (F S) (hao S hSf.1),hdt S (mem_filter.mp hSf.1).1,hSf.2]
      _ = (#D1:ℤ):=by simp
   have hef: ∑ S∈D0,bOf S=0:=
    sum_eq_zero fun S hS=>by
     have hSf:=mem_filter.mp hS;dsimp[bOf];rw[← hap S hSf.1,hdt (F S) (hao S hSf.1),hdt S (mem_filter.mp hSf.1).1,hSf.2]
   have hDneg_le: ∑ S∈Dneg,bOf S≤-(#Dneg:ℤ):=by
    calc ∑ S∈Dneg,bOf S≤ ∑ _S∈Dneg,(-1:ℤ):=sum_le_sum fun S hS=>by
          have hSf:=mem_filter.mp hS;dsimp[bOf];rw[← hap S hSf.1,hdt (F S) (hao S hSf.1),hdt S (mem_filter.mp hSf.1).1];omega
      _ = -(#Dneg:ℤ):=by simp
   have hU_le: ∑ S∈undefK,bOf S≤2*(h:ℤ):=by
    calc ∑ S∈undefK,bOf S≤ ∑ _S∈undefK,(2:ℤ):=sum_le_sum fun S hS=>
          hdr _ (H.sum_mem fun x hx=>AddSubgroup.subset_closure (mem_powerset.mp (mem_filter.mp (mem_filter.mp hS).1).1 hx))
      _ = 2*(h:ℤ):=by simp[h,mul_comm]
   have hHB_le: ∑ x∈Hfin\B,((lenH (x+δ):ℤ) - lenH x)≤2*(g0:ℤ):=by
    calc ∑ x∈Hfin\B,((lenH (x+δ):ℤ) - lenH x)≤ ∑ _x∈Hfin\B,(2:ℤ):=
          sum_le_sum fun x hx=>hdr x (mem_filter.mp (mem_sdiff.mp hx).1).2
      _ = 2*(#(Hfin\B):ℤ):=by simp[mul_comm]
      _≤2*(g0:ℤ):=by
          have:#(Hfin\B)≤ g0:=by
            calc #(Hfin\B)≤#(Finset.univ\B):=card_le_card (Finset.sdiff_subset_sdiff (subset_univ _) Subset.rfl)
              _ = g0:=by rw[Finset.card_sdiff_of_subset (subset_univ B),card_univ,ZMod.card M,haj]
          omega
   rw[hdy,hdz,hee,hef] at hdw;omega
  have hK_tot:#K=h+#D1+#D0+#Dneg:=by
   have hp1:K=defK∪undefK:=by ext S;simp[defK,undefK];tauto
   have hd1:Disjoint defK undefK:=Finset.disjoint_filter.mpr fun _ _ h1 h2=>h2 h1
   have hp2:defK=D1∪D0∪Dneg:=by
    ext S;simp only[D1,D0,Dneg,mem_union,mem_filter]
    constructor
    · intro hS;have:=haq S hS;by_cases h1:(#(F S):ℤ) - #S=1
      · left;left;exact ⟨hS,h1⟩
      · by_cases h0':(#(F S):ℤ) - #S=0
        · left;right;exact ⟨hS,h0' ⟩
        · right;exact ⟨hS,by omega⟩
    · rintro ((⟨hS,_⟩ | ⟨hS,_⟩) | ⟨hS,_⟩) <;> exact hS
   have hec:Disjoint D1 D0:=Finset.disjoint_filter.mpr fun _ _ h1 h2=>by omega
   have hed:Disjoint (D1∪D0) Dneg:=disjoint_left.mpr fun S hS hSn=>by
    have:=(mem_filter.mp hSn).2
    rcases mem_union.mp hS with h | h <;> (have:=(mem_filter.mp h).2;omega)
   rw[hp1,card_union_of_disjoint hd1,hp2,card_union_of_disjoint hed,card_union_of_disjoint hec];dsimp[h];omega
  omega
 have heg:∀ b∈A,b∉C→2*b∉C:=fun b hbA hbC hfa=>by
  rcases w (2*b) hfa with ⟨c',hc'C,h2c' ⟩;exact hbC ((hinj hbA (e hc'C) h2c'.symm) ▸ hc'C)
 have heh:addOrderOf g=2^p - 1:=by
  have hdvd:addOrderOf g∣2^p - 1:=
   addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
    rw[nsmul_eq_mul,Nat.cast_sub (Nat.one_le_two_pow),Nat.cast_one,sub_mul,one_mul,Nat.cast_pow,Nat.cast_ofNat,hcyc,sub_self])
  have hej:IsValidMod (C.image (fun x=>-g+((1:(ZMod M)ˣ):ZMod M)*x)):=
   z0 1 (-g) (by
    intro m hm hs x hx
    let m':ZMod M→ℕ:=fun y=>if y∈C then m y else 1
    have h1: ∑ y∈A,m' y=#A:=by
     have:=Finset.sum_sdiff e (f:=m')
     rw[← this,sum_congr rfl fun y hy=>if_pos hy,sum_congr rfl fun y hy=>if_neg (mem_sdiff.mp hy).2,hm,sum_const,smul_eq_mul,mul_one,add_comm,Finset.card_sdiff_of_subset e]
     have:=card_le_card e;omega
    have h2: ∑ y∈A,(m' y:ZMod M)*y= ∑ y∈A,y:=by
     rw[← Finset.sum_sdiff e (f:=fun y=>(m' y:ZMod M)*y),
      ← Finset.sum_sdiff e (f:=fun y=>y)]
     have hs1: ∑ y∈C,(m' y:ZMod M)*y= ∑ y∈C,y:=by
      rw[sum_congr rfl fun y hy=>show (m' y:ZMod M)*y=(m y:ZMod M)*y by simp[m',hy]];exact hs
     have hs2: ∑ y∈A\C,(m' y:ZMod M)*y= ∑ y∈A\C,y:=
      sum_congr rfl fun y hy=>by dsimp[m'];rw[if_neg (mem_sdiff.mp hy).2];simp
     rw[hs1,hs2]
    have:=hA m' h1 h2 x (e hx);dsimp[m'] at this;rwa [if_pos hx] at this)
  have hem:(0:ZMod M)∈C.image (fun x=>-g+(1:(ZMod M)ˣ)*x):=
   mem_image.mpr ⟨g,mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩,by simp⟩
  have hge:2^(p - 1)≤ addOrderOf g:=by
   let D:=(C.image (fun x=>-g+(1:(ZMod M)ˣ)*x)).erase 0
   have heo:#D=p - 1:=by
    rw[card_erase_of_mem hem,card_image_of_injective _ (fun x y h=>by simpa using h),n]
   have hep:D.powerset.image (fun S=> ∑ x∈S,x)⊆Finset.univ.filter (fun x:ZMod M=>x∈AddSubgroup.zmultiples g):=by
    intro y hy;rcases mem_image.mp hy with ⟨S,hS,rfl⟩;refine mem_filter.mpr ⟨mem_univ _,(AddSubgroup.zmultiples g).sum_mem fun x hx=>?_⟩;have hx':=Finset.mem_of_mem_erase (mem_powerset.mp hS hx);rcases mem_image.mp hx' with ⟨c,hc,rfl⟩;rcases mem_image.mp hc with ⟨k,_,rfl⟩
    exact ⟨(2^k:ℤ) - 1,by simp[zsmul_eq_mul];ring⟩
   calc 2^(p - 1)=#D.powerset:=by rw[Finset.card_powerset,heo]
     _ = #(D.powerset.image fun S=> ∑ x∈S,x):=(card_image_of_injOn fun S1 h1 S2 h2 heq=>
         z1 hej hem (mem_powerset.mp h1)
           (mem_powerset.mp h2) heq).symm
     _≤#(Finset.univ.filter fun x:ZMod M=>x∈AddSubgroup.zmultiples g):=card_le_card hep
     _ = addOrderOf g:=by
         have:=Nat.card_zmultiples g
         rw[Nat.card_eq_fintype_card] at this;simpa[Fintype.card_subtype] using this
  rcases hdvd with ⟨q,hq⟩
  have hq_pos:0< q:=by
   have:0<2^p - 1:=by
    have:16≤2^p:=by
     calc 16=2^4:=by norm_num
       _≤2^p:=Nat.pow_le_pow_right (by norm_num) hp
    omega
   by_contra h0q;have:q=0:=by omega
   rw[this,mul_zero] at hq;omega
  have hq1:q=1:=by
   by_contra hde
   have het:2*2^(p - 1)=2^p:=by
    conv_rhs=>rw[show p=(p - 1)+1 by omega,pow_succ']
   have h2q:2≤ q:=by omega
   have hmul:=Nat.mul_le_mul_left (addOrderOf g) h2q;have hpos_p:1≤2^p:=Nat.one_le_two_pow
   have hge2:2^p≤ addOrderOf g*2:=by linarith [hge,het]
   omega
  rw[hq1,mul_one] at hq;exact hq.symm
 have hew:∀ b∈A\C,2*b=0:=by
  intro b hb;have hbA:=(mem_sdiff.mp hb).1;have hbC:=(mem_sdiff.mp hb).2
  by_contra h2b0
  have h2bA:2*b∈A:=(hak b hbA).resolve_right h2b0;have hfa:2*b∉C:=heg b hbA hbC
  let orb:ℕ→ ZMod M:=fun k=>(2^k:ZMod M)*b
  have hfb:∀ k,(∀ j< k,orb j∈A\C∧2*orb j≠0)→ orb k∈A\C:=fun k=>by
   induction k with
   | zero=>intro _;simpa[orb] using hb
   | succ k ih=>
    intro hha
    have hk:=hha k (by omega)
    have hda:orb (k+1)=2*orb k:=by dsimp[orb];rw[pow_succ'];ring
    have hfc:=(hak (orb k) (mem_sdiff.mp hk.1).1).resolve_right hk.2;have hfd:=heg (orb k) (mem_sdiff.mp hk.1).1 (mem_sdiff.mp hk.1).2;rw[hda];exact mem_sdiff.mpr ⟨hfc,hfd⟩
  have hhit:(∃ k,1≤ k∧(∀ j≤ k,orb j∈A\C)∧(∀ j< k,2*orb j≠0)∧2*orb k=0)∨
   (∃ s t,s< t∧(∀ j< t,orb j∈A\C)∧orb s=orb t):=by
   let P:ℕ→ Prop:=fun k=>¬ (orb k∈A\C∧2*orb k≠0)∨∃ s< k,orb s=orb k
   have hex:∃ k,P k:=by
    by_contra hha;push Not at hha
    have hfg:Function.Injective orb:=fun s t hst=>by
     rcases lt_trichotomy s t with h | h | h
     · exact absurd (Or.inr ⟨s,h,hst⟩) (hha t)
     · exact h
     · exact absurd (Or.inr ⟨t,h,hst.symm⟩) (hha s)
    exact absurd (Set.infinite_range_of_injective hfg) (Set.toFinite _ |>.not_infinite)
   let k:=Nat.find hex
   have hk:=Nat.find_spec hex
   have hfh:∀ j< k,orb j∈A\C∧2*orb j≠0:=fun j hj=>by
    have h:=Nat.find_min hex hj;dsimp only[P] at h;push Not at h;exact h.1
   have hfi:orb k∈A\C:=hfb k hfh;rcases hk with hnot | ⟨s,hsk,hst⟩
   · left
     have h2k:2*orb k=0:=by by_contra hne;exact hnot ⟨hfi,hne⟩
     have hk1:1≤ k:=by
      by_contra hk0
      exact h2b0 (by rw[show k=0 by omega] at h2k;simpa[orb] using h2k)
     exact ⟨k,hk1,fun j hj=>by rcases lt_or_eq_of_le hj with h | rfl;exact (hfh j h).1;exact hfi,fun j hj=>(hfh j hj).2,h2k⟩
   · right;exact ⟨s,k,hsk,fun j hj=>(hfh j hj).1,hst⟩
  rcases hhit with ⟨k,hk1,hallAC,hnz,h2η⟩ | ⟨s,t,hst,hallAC,heq_st⟩
  ·
   let η:=orb k
   have hηA:η∈A:=(mem_sdiff.mp (hallAC k le_rfl)).1;have hηC:η∉C:=(mem_sdiff.mp (hallAC k le_rfl)).2
   have h2b_ne_b:2*b≠ b:=fun h=>h0 ((show b=0 by linear_combination h) ▸ hbA)
   have hfm:2*b∈A\C:=by simpa[orb] using hallAC 1 hk1
   have hη_ne_b:η≠ b:=fun h=>h2b0 (by rw[← h];exact h2η)
   have hfn:#(A\C)=#A - p:=Finset.card_sdiff_of_subset e |>.trans (by rw[n])
   by_cases hpe:p % 2=0
   ·
    let m:ZMod M→ℕ:=fun x=>(if x∈A\C then 1 else 0)+(if x=η then p else 0)
    have hmc: ∑ x∈A,m x=#A:=by
     rw[sum_add_distrib]
     have h1: ∑ x∈A,(if x∈A\C then 1 else 0)=#(A\C):=by
      rw[Finset.sum_ite,sum_const,smul_eq_mul,mul_one,sum_const_zero,add_zero,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sdiff_subset]
     rw[h1,hfn];simp[hηA];have:=card_le_card e;omega
    have hms: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈A,x:=by
     have hpη:(p:ZMod M)*η=0:=by
      rw[show p=2*(p / 2) by omega,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_comm ((p / 2:ℕ):ZMod M),← mul_assoc,h2η,zero_mul]
     calc ∑ x∈A,(m x:ZMod M)*x
         = ∑ x∈A\C,x+(p:ZMod M)*η:=by
           have h1: ∑ x∈A,(if x∈A\C then (1:ZMod M) else 0)*x= ∑ x∈A\C,x:=by
             have:∀ x,(if x∈A\C then (1:ZMod M) else 0)*x=if x∈A\C then x else 0:=fun x=>by split_ifs <;> simp
             simp_rw[this];rw[Finset.sum_ite,sum_const_zero,add_zero,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sdiff_subset]
           have: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈A,(if x∈A\C then (1:ZMod M) else 0)*x+ ∑ x∈A,(if x=η then (p:ZMod M) else 0)*x:=by
             rw[← sum_add_distrib];exact sum_congr rfl fun x _ => by dsimp[m];push_cast;ring
           rw[this,h1];simp[ite_mul,hηA]
       _ = ∑ x∈A\C,x+ ∑ x∈C,x:=by rw[hpη,hh]
       _ = ∑ x∈A,x:=Finset.sum_sdiff e
    have:=hA m hmc hms g (e (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩))
    dsimp[m] at this
    have hgC:g∈C:=mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩
    have hgη:g≠η:=fun h=>hηC (h ▸ hgC);simp[mem_sdiff,hgC,hgη] at this
   ·
    let m:ZMod M→ℕ:=fun x=>
     (if x∈(A\C).erase (2*b) then 1 else 0)+(if x=b then 2 else 0)+(if x=η then p - 1 else 0)
    have hmc: ∑ x∈A,m x=#A:=by
     rw[sum_add_distrib,sum_add_distrib]
     have h1: ∑ x∈A,(if x∈(A\C).erase (2*b) then 1 else 0)=#((A\C).erase (2*b)):=by
      rw[Finset.sum_ite,sum_const,smul_eq_mul,mul_one,sum_const_zero,add_zero,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr ((erase_subset _ _).trans sdiff_subset)]
     rw[h1,card_erase_of_mem hfm,hfn];simp[hbA,hηA];have:=card_pos.mpr ⟨2*b,hfm⟩;have:=card_le_card e;omega
    have hms: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈A,x:=by
     have hpη:((p - 1:ℕ):ZMod M)*η=0:=by
      rw[show p - 1=2*((p - 1) / 2) by omega,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_comm (((p - 1) / 2:ℕ):ZMod M),← mul_assoc,h2η,zero_mul]
     have h1: ∑ x∈A,(if x∈(A\C).erase (2*b) then (1:ZMod M) else 0)*x= ∑ x∈(A\C).erase (2*b),x:=by
      have:∀ x,(if x∈(A\C).erase (2*b) then (1:ZMod M) else 0)*x=if x∈(A\C).erase (2*b) then x else 0:=fun x=>by split_ifs <;> simp
      simp_rw[this];rw[Finset.sum_ite,sum_const_zero,add_zero,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr ((erase_subset _ _).trans sdiff_subset)]
     have: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈(A\C).erase (2*b),x+2*b+((p - 1:ℕ):ZMod M)*η:=by
      calc ∑ x∈A,(m x:ZMod M)*x
          = ∑ x∈A,(if x∈(A\C).erase (2*b) then (1:ZMod M) else 0)*x+
            ∑ x∈A,(if x=b then (2:ZMod M) else 0)*x+
            ∑ x∈A,(if x=η then ((p - 1:ℕ):ZMod M) else 0)*x:=by
              rw[← sum_add_distrib,← sum_add_distrib]
              exact sum_congr rfl fun x _ => by dsimp[m];push_cast;ring
        _ = _:=by rw[h1];simp[ite_mul,hbA,hηA]
     rw[this,add_comm (∑ x∈(A\C).erase (2*b),x) (2*b),Finset.add_sum_erase (A\C) (fun x=>x) hfm,hpη,add_zero]
     calc ∑ x∈A\C,x= ∑ x∈C,x+ ∑ x∈A\C,x:=by rw[hh,zero_add]
       _ = ∑ x∈A,x:=by rw[add_comm];exact Finset.sum_sdiff e
    have hgC:g∈C:=mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩
    have hgb:g≠ b:=fun h=>hbC (h ▸ hgC);have hgη:g≠η:=fun h=>hηC (h ▸ hgC)
    have:=hA m hmc hms g (e hgC)
    dsimp[m] at this;simp[mem_sdiff,hgC,hgb,hgη] at this
  ·
   have hlen:1≤ t - s:=by omega
   have hfq:(2^(t - s):ZMod M)*orb s=orb s:=by
    have hfr:∀ r,(2^r:ZMod M)*orb s=(2^r:ZMod M)*orb (s+(t - s)):=fun r=>by
     rw[show s+(t - s)=t by omega,heq_st]
    clear hfr
    have hfs:∀ i≤ s,orb (s - i)=orb (t - i):=fun i=>by
     induction i with
     | zero=>intro _;simpa using heq_st
     | succ i ih=>
      intro hi
      have h1:2*orb (s - (i+1))=orb (s - i):=by dsimp[orb];rw[← mul_assoc,← pow_succ',show s - (i+1)+1=s - i by omega]
      have h2:2*orb (t - (i+1))=orb (t - i):=by dsimp[orb];rw[← mul_assoc,← pow_succ',show t - (i+1)+1=t - i by omega]
      exact hinj (mem_sdiff.mp (hallAC (s - (i+1)) (by omega))).1
       (mem_sdiff.mp (hallAC (t - (i+1)) (by omega))).1 (by show 2*orb (s - (i+1))=2*orb (t - (i+1));rw[h1,h2,ih (by omega)])
    have h0eq:orb 0=orb (t - s):=by simpa using hfs s le_rfl
    have hfu:(2^(t - s):ZMod M)*orb s=(2^s:ZMod M)*orb (t - s):=by
     dsimp[orb];rw[← mul_assoc,← mul_assoc,← pow_add,← pow_add,add_comm]
    rw[hfu,← h0eq];dsimp[orb];simp
   let C':=(Finset.range (t - s)).image fun j=>(2^j:ZMod M)*orb s
   have hfv:C' ⊆A\C:=fun x hx=>by
    rcases mem_image.mp hx with ⟨j,hj,rfl⟩;have hjl:=mem_range.mp hj
    have:(2^j:ZMod M)*orb s=orb (s+j):=by dsimp[orb];rw[← mul_assoc,← pow_add,add_comm]
    rw[this];exact hallAC (s+j) (by omega)
   have hfx:∀ c∈C',∃ c' ∈C',2*c' =c:=fun c hc=>by
    rcases mem_image.mp hc with ⟨j,hj,rfl⟩;have hjl:=mem_range.mp hj;by_cases hj0:j=0
    · subst hj0
      refine ⟨(2^(t - s - 1):ZMod M)*orb s,mem_image.mpr ⟨t - s - 1,mem_range.mpr (by omega),rfl⟩,?_⟩
      rw[← mul_assoc,← pow_succ',show t - s - 1+1=t - s by omega,hfq];simp
    · refine ⟨(2^(j - 1):ZMod M)*orb s,mem_image.mpr ⟨j - 1,mem_range.mpr (by omega),rfl⟩,?_⟩
      rw[← mul_assoc,← pow_succ',show j - 1+1=j by omega]
   exact z50 hA h0 e (hfv.trans sdiff_subset)
    (disjoint_left.mpr fun x hxC hxC' =>(mem_sdiff.mp (hfv hxC')).2 hxC)
    o ⟨orb s,mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩⟩ hh hfx
 by_cases hgx:A\C=∅
 · left;have hAC:A=C:=Finset.Subset.antisymm (sdiff_eq_empty_iff_subset.mp hgx) e
   have hpA:p=#A:=by rw[hAC,n]
   have hleM:2^#A - 1≤ M:=by
    have:addOrderOf g≤ M:=by
     have:=Nat.card_zmultiples g
     calc addOrderOf g=Nat.card (AddSubgroup.zmultiples g):=this.symm
       _≤ Nat.card (ZMod M):=Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
       _ = M:=by simp[Nat.card_eq_fintype_card,ZMod.card]
    rwa [heh,hpA] at this
   refine ⟨by omega,by rw[heh,hpA];omega,fun x hx=>?_⟩;rw[hAC] at hx;rcases mem_image.mp hx with ⟨k,_,rfl⟩;exact ⟨k,rfl⟩
 · right
   rcases Finset.nonempty_iff_ne_empty.mpr hgx with ⟨η,hη⟩;have hηA:=(mem_sdiff.mp hη).1;have hηC:=(mem_sdiff.mp hη).2;have h2η:2*η=0:=hew η hη
   have huniq_η:A\C={η}:=by
    ext x;simp only[mem_singleton]
    exact ⟨fun hx=>hinj (mem_sdiff.mp hx).1 hηA (by show 2*x=2*η;rw[hew x hx,h2η]),fun hx=>hx ▸ hη⟩
   have hga:A=insert η C:=by
    ext x;simp only[mem_insert];constructor
    · intro hx;by_cases hC:x∈C;exact Or.inr hC;exact Or.inl (mem_singleton.mp (huniq_η ▸ mem_sdiff.mpr ⟨hx,hC⟩))
    · rintro (rfl | hx);exact hηA;exact e hx
   have hgc:p=#A - 1:=by
    rw[hga,card_insert_of_notMem hηC,n];omega
   have hη_ord:addOrderOf η=2:=addOrderOf_eq_prime (by simpa[nsmul_eq_mul] using h2η) (fun h=>h0 (h ▸ hηA))
   have hgd:2∣M:=by
    have:=addOrderOf_dvd_card (x:=η)
    simpa[hη_ord,ZMod.card M] using this
   have hgf:2^p - 1∣M:=by
    have:=addOrderOf_dvd_card (x:=g)
    simpa[heh,ZMod.card M] using this
   have hcop:Nat.Coprime 2 (2^p - 1):=by
    apply Nat.coprime_two_left.mpr
    have h2m:2^p=2*2^(p - 1):=by
     conv_lhs=>rw[show p=(p - 1)+1 by omega,pow_succ']
    have hm1:1≤2^(p - 1):=Nat.one_le_two_pow;rw[Nat.odd_iff,h2m]
    exact (by omega:(2*2^(p - 1) - 1) % 2=1)
   have hgi:2*(2^p - 1)∣M:=hcop.mul_dvd_of_dvd_of_dvd hgd hgf
   have hMeq:M=2^#A - 2:=by
    have hda:2*(2^p - 1)=2^#A - 2:=by
     have hpa:#A=p+1:=by omega
     have hp1:1≤2^p:=Nat.one_le_two_pow;rw[hpa,pow_succ'];omega
    rw[hda] at hgi;have h16:16≤2^p:=
     calc 16=2^4:=by norm_num
       _≤2^p:=Nat.pow_le_pow_right (by norm_num) hp
    have h2pA:2^#A=2*2^p:=by rw[show #A=p+1 by omega,pow_succ']
    rcases hgi with ⟨q,hq⟩
    have hq_ne0:q≠0:=by intro h0q;rw[h0q,mul_zero] at hq;exact NeZero.ne M hq
    have hq1:q=1:=by
     by_contra hne
     have h2q:2≤ q:=by omega
     have hmul:=Nat.mul_le_mul_left (2^#A - 2) h2q
     have hlt:2^#A<(2^#A - 2)*2:=by omega
     omega
    rw[hq1,mul_one] at hq;exact hq
   have hgl:#A % 2=0:=by
    by_contra hodd
    let m:ZMod M→ℕ:=fun x=>if x=η then #A else 0
    have hmc: ∑ x∈A,m x=#A:=by simp[m,hηA]
    have hms: ∑ x∈A,(m x:ZMod M)*x= ∑ x∈A,x:=by
     have hη_sum:(#A:ZMod M)*η=η:=by
      rw[show #A=2*(#A / 2)+1 by omega,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,add_mul,one_mul,
       mul_assoc,mul_comm ((#A / 2:ℕ):ZMod M),← mul_assoc,h2η,zero_mul,zero_add]
     have hgm: ∑ x∈A,x=η:=by rw[hga,sum_insert hηC,hh,add_zero]
     simp[m,ite_mul,hηA,hη_sum,hgm]
    have:=hA m hmc hms g (e (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩))
    have hgη:g≠η:=fun h=>hηC (h ▸ mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩)
    simp[m,hgη] at this
   refine ⟨hMeq,hgl,by rwa [hgc] at heh,by rwa [hgc] at hcyc,η,hηA,h2η,fun x hx hne=>?_⟩
   have hxC:x∈C:=by rw[hga,mem_insert] at hx;exact hx.resolve_left hne
   rcases mem_image.mp hxC with ⟨k,_,rfl⟩;exact ⟨k,rfl⟩
theorem four_consecutive_implies_basic_full {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 (h0:(0:ZMod M)∉A) (hM:M<2^#A)
 {g:ZMod M} (hg1:g∈A) (hg2:2*g∈A) (hg4:4*g∈A) (hg8:8*g∈A)
 (hdist:g≠2*g∧g≠4*g∧g≠8*g∧2*g≠4*g∧2*g≠8*g∧4*g≠8*g) :
 (M=2^#A - 1∧addOrderOf g=M∧∀ x∈A,∃ k:ℕ,x=(2^k:ZMod M)*g)∨
 (M=2^#A - 2∧#A % 2=0∧addOrderOf g=2^(#A - 1) - 1∧(2^(#A - 1):ZMod M)*g=g∧∃ η∈A,2*η=0∧∀ x∈A,x≠η→∃ k:ℕ,x=(2^k:ZMod M)*g):=by
 let orb:ℕ→ ZMod M:=fun k=>(2^k:ZMod M)*g
 have a:∀ k,4≤ k→(∀ j< k,orb j∈A)→
  (∀ i j,i< k→ j< k→ i≠ j→ orb i≠ orb j)→
  orb k∈A∨orb k=0:=fun k hk hmem hnd=>by
  have h4:∀ r<4,orb (k - 4+r)∈A:=fun r hr=>hmem _ (by omega)
  have b:∀ r,(2^r:ZMod M)*orb (k - 4)=orb (k - 4+r):=fun r=>by
   dsimp[orb];rw[← mul_assoc,← pow_add,add_comm]
  have c:(2:ZMod M)*orb (k - 4)=orb (k - 3)∧
   (4:ZMod M)*orb (k - 4)=orb (k - 2)∧
   (8:ZMod M)*orb (k - 4)=orb (k - 1):=by
   refine ⟨?_,?_,?_⟩
   · have:=b 1;rw[show k - 4+1=k - 3 by omega] at this;simpa using this
   · have:=b 2;rw[show k - 4+2=k - 2 by omega] at this;norm_num at this;exact this
   · have:=b 3;rw[show k - 4+3=k - 1 by omega] at this;norm_num at this;exact this
  have d:=z4b hA hinj hM (g:=orb (k - 4))
   (by have:=h4 0 (by omega);rwa [add_zero] at this)
   (c.1 ▸ hmem (k - 3) (by omega))
   (c.2.1 ▸ hmem (k - 2) (by omega))
   (c.2.2 ▸ hmem (k - 1) (by omega))
   ⟨c.1 ▸ hnd (k - 4) (k - 3) (by omega) (by omega) (by omega),
    c.2.1 ▸ hnd (k - 4) (k - 2) (by omega) (by omega) (by omega),
    c.2.2 ▸ hnd (k - 4) (k - 1) (by omega) (by omega) (by omega),
    c.1 ▸ c.2.1 ▸ hnd (k - 3) (k - 2) (by omega) (by omega) (by omega),
    c.1 ▸ c.2.2 ▸ hnd (k - 3) (k - 1) (by omega) (by omega) (by omega),
    c.2.1 ▸ c.2.2 ▸ hnd (k - 2) (k - 1) (by omega) (by omega) (by omega)⟩
  have e:16*orb (k - 4)=orb k:=by
   have:=b 4;norm_num at this;simpa[show k - 4+4=k by omega] using this
  rwa [e] at d
 let P:ℕ→ Prop:=fun k=>orb k=0∨∃ j< k,orb j=orb k
 have f:∃ k,P k:=by
  by_contra hall;push Not at hall
  have l:∀ k,orb k≠0∧∀ j< k,orb j≠ orb k:=fun k=>by
   have h:=hall k;dsimp only[P] at h;push Not at h;exact h
  have m:Function.Injective orb:=fun i j hij=>by
   rcases lt_trichotomy i j with h | h | h
   · exact absurd hij ((l j).2 i h)
   · exact h
   · exact absurd hij.symm ((l i).2 j h)
  exact absurd (Set.infinite_range_of_injective m) (Set.toFinite _ |>.not_infinite)
 let p:=Nat.find f
 have n:=Nat.find_spec f
 have o:∀ k< p,orb k≠0∧∀ j< k,orb j≠ orb k:=fun k hk=>by
  have:=Nat.find_min f hk;dsimp only[P] at this;push Not at this;exact this
 have q:∀ i j,i< p→ j< p→ i≠ j→ orb i≠ orb j:=fun i j hi hj hij=>by
  rcases lt_or_gt_of_ne hij with h | h
  · exact (o j hj).2 i h
  · exact ((o i hi).2 j h).symm
 have s:4≤ p:=by
  by_contra hlt
  have t:orb 0=g:=by simp[orb]
  have u:orb 1=2*g:=by simp[orb]
  have v:orb 2=4*g:=by dsimp[orb];norm_num
  have w:orb 3=8*g:=by dsimp[orb];norm_num
  have y:∀ k<4,orb k∈A:=fun k hk=>by
   interval_cases k
   · exact t ▸ hg1
   · exact u ▸ hg2
   · exact v ▸ hg4
   · exact w ▸ hg8
  have z:∀ i j,i<4→ j<4→ i≠ j→ orb i≠ orb j:=fun i j hi hj hij=>by
   interval_cases i <;> interval_cases j <;>
    simp only[t,u,v,w] <;>
    first | omega | exact hdist.1 | exact hdist.2.1 | exact hdist.2.2.1 | exact hdist.2.2.2.1 | exact hdist.2.2.2.2.1 | exact hdist.2.2.2.2.2 | exact hdist.1.symm | exact hdist.2.1.symm | exact hdist.2.2.1.symm | exact hdist.2.2.2.1.symm | exact hdist.2.2.2.2.1.symm | exact hdist.2.2.2.2.2.symm
  rcases n with hzero | ⟨j,hjp,heq⟩
  · exact h0 (hzero ▸ y p (by omega))
  · exact z j p (by omega) (by omega) (by omega) heq
 have ha:∀ k< p,orb k∈A:=fun k=>by
  induction k using Nat.strong_induction_on with
  | h k ih=>
   intro hkp;by_cases h4:k<4
   · interval_cases k <;> dsimp[orb] <;> norm_num <;> assumption
   · have hb:∀ j< k,orb j∈A:=fun j hj=>ih j hj (by omega)
     have d:=a k (by omega) hb (fun i j hi hj=>q i j (by omega) (by omega))
     exact d.resolve_right (o k hkp).1
 rcases n with hzero | ⟨j,hjp,heq⟩
 · exact (z4e hA hM s ha q hzero h0).elim
 · have hj0:j=0:=by
    by_contra hne
    have h1:2*orb (j - 1)=orb j:=by dsimp[orb];rw[← mul_assoc,← pow_succ',show j - 1+1=j by omega]
    have h2:2*orb (p - 1)=orb p:=by dsimp[orb];rw[← mul_assoc,← pow_succ',show p - 1+1=p by omega]
    have:=hinj (ha (j - 1) (by omega)) (ha (p - 1) (by omega)) (by show 2*orb (j - 1)=2*orb (p - 1);rw[h1,h2,heq])
    exact q (j - 1) (p - 1) (by omega) (by omega) (by omega) this
   subst hj0
   exact z51 hA hinj h0 hM s ha q (by simpa[orb] using heq.symm)

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R3.H1 :=
by intro M _ A hA hinj h0 hM g hg1 hg2 hg4 hg8 hdist; exact four_consecutive_implies_basic_full hA hinj h0 hM hg1 hg2 hg4 hg8 hdist
