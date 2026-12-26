import OMAReductions.R_Arxiv_2607_08366_min_modulus_R3_H2_R1
open Finset
open scoped Classical
open Arxiv.«2607.08366»
private abbrev qme:=@Finset.mem_of_mem_erase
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
    rw[Finset.sum_boole,Nat.cast_id];congr 1;ext x;simp only[mem_filter,and_iff_right_iff_imp];intro hx;exact qme (hS hx)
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
          congr 1;ext x;simp only[mem_filter,and_iff_right_iff_imp];exact fun hx=>qme (hS hx)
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
    · intro o;have j:x∈A:=qme (hS o);have k:=g x j;simp only[m,o,n,ite_true,ite_false,add_zero] at k
      by_contra p
      have l:x∈A\T:=mem_sdiff.mpr ⟨j,p⟩;simp[l] at k
    · intro p;have j:x∈A:=qme (hT p);have k:=g x j;have l:x∉A\T:=fun h=>(mem_sdiff.mp h).2 p;simp only[m,l,n,ite_false,add_zero] at k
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
      · have:x∈r'.1.erase e:=h1 ▸ mem_erase.mpr ⟨hh,hx⟩;exact Finset.mem_insert_of_mem (qme this)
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
lemma z17 {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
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
     · rw[hz];exact qme (ha ▸ Finset.mem_singleton_self a)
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
  refine ⟨r1,r2,r3,r4,h1,qme h2',qme h3',
   qme h4',(Finset.ne_of_mem_erase h2').symm,
   (Finset.ne_of_mem_erase h3').symm,(Finset.ne_of_mem_erase h4').symm,h23,h24,h34,?_⟩
  ext x;constructor
  · intro hx;by_cases hx1:x=r1
    · simp[hx1]
    · have:x∈F.erase r1:=mem_erase.mpr ⟨hx1,hx⟩;rw[heq] at this;simp only[mem_insert,mem_singleton] at this ⊢;exact Or.inr this
  · intro hx;simp only[mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h1
    · exact qme h2'
    · exact qme h3'
    · exact qme h4'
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
     · rw[hz];exact qme (hu ▸ Finset.mem_singleton_self u)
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
     · rw[hz];exact qme (hw ▸ Finset.mem_singleton_self w)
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
lemma z18 {n:ℕ} (f:Fin n→ Fin n) (hf:StrictMono f) (k:Fin n) :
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
def z19 (p q i j:ℕ):ℚ:=
 (Nat.choose (p+q) p:ℚ)*(Nat.choose (i+j) i:ℚ) /
  (Nat.choose (p+q+i+j) (p+i):ℚ)
lemma z1a (p q:ℕ):∀ s i j:ℕ,i+j=s→1≤ s→
 z19 p q i j≤(1+(max p q:ℚ)) / (1+(p+q:ℚ)):=by
 intro s;induction s with
 | zero=>intro _ _ _ h;omega
 | succ s ih=>
  intro i j hij _;by_cases hs0:s=0
  · subst hs0
    rcases (by omega:(i=1∧j=0)∨(i=0∧j=1)) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have a:(0:ℚ)< Nat.choose (p+q+1) (p+1):=by exact_mod_cast Nat.choose_pos (by omega)
      have b:(0:ℚ)<1+(p+q:ℚ):=by positivity
      dsimp[z19];simp only[Nat.choose_self,Nat.cast_one,mul_one];rw[div_le_div_iff₀ a b];have c:(Nat.choose (p+q) p:ℚ)*(1+(p+q:ℚ))=
       (Nat.choose (p+q+1) (p+1):ℚ)*(p+1:ℚ):=by
       have:=Nat.add_one_mul_choose_eq (p+q) p
       have hq:((p+q+1:ℕ):ℚ)*(Nat.choose (p+q) p:ℚ)=
        (Nat.choose (p+q+1) (p+1):ℚ)*((p+1:ℕ):ℚ):=by exact_mod_cast this
       push_cast at hq;linarith
      have d:(p:ℚ)≤ max (p:ℚ) q:=le_max_left _ _
      rw[show p+q+1+0=p+q+1 by omega];nlinarith [c,d,a]
    · have a:(0:ℚ)< Nat.choose (p+q+1) p:=by exact_mod_cast Nat.choose_pos (by omega)
      have b:(0:ℚ)<1+(p+q:ℚ):=by positivity
      dsimp[z19];simp only[Nat.choose_zero_right,Nat.cast_one,mul_one];rw[div_le_div_iff₀ a b];have e:Nat.choose (p+q+1) p=Nat.choose (p+q+1) (q+1):=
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
     ((i:ℚ) / (i+j:ℚ))*z19 p q i j=
     ((p+i:ℚ) / (p+q+i+j:ℚ))*z19 p q (i - 1) j:=fun hi=>by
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
     dsimp[z19];rw[n,o,r];field_simp[t.ne',u.ne',v.ne',l.ne']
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
     ((j:ℚ) / (i+j:ℚ))*z19 p q i j=
     ((q+j:ℚ) / (p+q+i+j:ℚ))*z19 p q i (j - 1):=fun hj=>by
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
     dsimp[z19];rw[n,o];field_simp[t.ne',u.ne',v.ne',l.ne']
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
    have hti:((i:ℚ) / (i+j:ℚ))*z19 p q i j≤
     ((p+i:ℚ) / (p+q+i+j:ℚ))*((1+(max p q:ℚ)) / (1+(p+q:ℚ))):=by
     by_cases hi:1≤ i
     · rw[m hi];exact mul_le_mul_of_nonneg_left (ih (i - 1) j (by omega) k) (by positivity)
     · have hi0:i=0:=by omega
       subst hi0;simp only[Nat.cast_zero,zero_div,zero_mul];positivity
    have htj:((j:ℚ) / (i+j:ℚ))*z19 p q i j≤
     ((q+j:ℚ) / (p+q+i+j:ℚ))*((1+(max p q:ℚ)) / (1+(p+q:ℚ))):=by
     by_cases hj:1≤ j
     · rw[w hj];exact mul_le_mul_of_nonneg_left (ih i (j - 1) (by omega) k) (by positivity)
     · have hj0:j=0:=by omega
       subst hj0;simp only[Nat.cast_zero,zero_div,zero_mul];positivity
    have he:((p+i:ℚ) / (p+q+i+j:ℚ))+((q+j:ℚ) / (p+q+i+j:ℚ))=1:=by
     field_simp[l.ne'];ring
    calc z19 p q i j=(((i:ℚ) / (i+j:ℚ))+((j:ℚ) / (i+j:ℚ)))*z19 p q i j:=by rw[hb,one_mul]
      _≤(((p+i:ℚ) / (p+q+i+j:ℚ))+((q+j:ℚ) / (p+q+i+j:ℚ)))*
          ((1+(max p q:ℚ)) / (1+(p+q:ℚ))):=by linarith
      _ = (1+(max p q:ℚ)) / (1+(p+q:ℚ)):=by rw[he,one_mul]
def z1b {α:Type*} [DecidableEq α] {E:Finset α} (π:E ≃ Fin #E) (r:SRow α):Prop:=
 ∀ x∈r.1,∀ y∈r.2,∀ (hx:x∈E) (hy:y∈E),(π ⟨x,hx⟩).val<(π ⟨y,hy⟩).val
def z1c {α:Type*} [DecidableEq α] {E:Finset α} (π:E ≃ Fin #E) (r:SRow α)
 (s t:α):Prop:=
 ∃ (_hs:s∈r.1) (_ht:t∈r.2) (hsE:s∈E) (htE:t∈E),
  (π ⟨t,htE⟩).val<(π ⟨s,hsE⟩).val∧
  (∀ x∈r.1.erase s,∀ (hxE:x∈E),(π ⟨x,hxE⟩).val<(π ⟨t,htE⟩).val)∧
  (∀ y∈r.2.erase t,∀ (hyE:y∈E),(π ⟨s,hsE⟩).val<(π ⟨y,hyE⟩).val)
lemma z1d {α:Type*} [DecidableEq α] (E U:Finset α) (hUE:U⊆E)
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
lemma z1e {α:Type*} [DecidableEq α] (E U:Finset α) (hUE:U⊆E) (σ:U ≃ Fin #U) :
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
     intro k;have hk:=z18 _ f k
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
         have hc:=(mem_powersetCard.mp hS).2;dsimp[fiber];rw[dif_pos hc];exact z1d E U hUE S hc σ
   _ = slots.card*(#E - #U).factorial:=by simp
   _ = Nat.choose #E #U*(#E - #U).factorial:=by
         simp[slots,card_powersetCard,Fintype.card_fin]
lemma z1f {α:Type*} [DecidableEq α] (P Q:Finset α) (hd:Disjoint P Q) :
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
lemma z20 {α:Type*} [DecidableEq α] (E:Finset α) (r:SRow α)
 (h1:r.1⊆E) (h2:r.2⊆E) (hd:Disjoint r.1 r.2) :
 ((Finset.univ.filter fun π:E ≃ Fin #E=>z1b π r).card:ℚ)=
 (#E).factorial*z6 r:=by
 classical
 let U:=r.1∪r.2
 have c:U⊆E:=union_subset h1 h2;have d:#U=#r.1+#r.2:=card_union_of_disjoint hd
 let goodOrders:Finset (U ≃ Fin #U):=Finset.univ.filter fun σ=>
  ∀ x∈r.1,∀ y∈r.2,∀ (hx:x∈U) (hy:y∈U),(σ ⟨x,hx⟩).val<(σ ⟨y,hy⟩).val
 have e:(Finset.univ.filter fun π:E ≃ Fin #E=>z1b π r)=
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
  have o:∀ k,σ1 (σ2.symm k)=k:=z18 _ n;ext u
  have:=o (σ2 u);simp only[Equiv.symm_apply_apply] at this
  exact (congrArg Fin.val this)
 rw[e,card_biUnion j];have p:(∑ σ∈goodOrders,(Finset.univ.filter fun π:E ≃ Fin #E=>
  ∀ u v:U,(π ⟨u.1,c u.2⟩).val<(π ⟨v.1,c v.2⟩).val↔(σ u).val<(σ v).val).card)*
  Nat.choose (#r.1+#r.2) #r.1=(#E).factorial:=by
  calc _ = goodOrders.card*(Nat.choose #E #U*(#E - #U).factorial)*Nat.choose (#r.1+#r.2) #r.1:=by
            congr 1;exact (sum_congr rfl fun σ _ => z1e E U c σ).trans (by simp)
    _ = ((#r.1).factorial*(#r.2).factorial*Nat.choose (#r.1+#r.2) #r.1)*
          (Nat.choose #E #U*(#E - #U).factorial):=by
            rw[z1f r.1 r.2 hd];ring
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
lemma z21 {α:Type*} [DecidableEq α] {E:Finset α}
 {π:E ≃ Fin #E} {r r':SRow α} {s t:α}
 (h1:r.1⊆E) (h2:r.2⊆E) (h1':r'.1⊆E) (h2':r'.2⊆E)
 (himg:z1c π r s t) (hsep:z1b π r')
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
lemma z22 {α:Type*} [DecidableEq α] (W U:Finset α) (hUW:U⊆W) (σ:U ≃ Fin #U) :
 ((Finset.univ.filter fun τ:W ≃ Fin #W=>
  ∀ u v:U,(τ ⟨u.1,hUW u.2⟩).val<(τ ⟨v.1,hUW v.2⟩).val↔(σ u).val<(σ v).val).card:ℚ)*
 (#U).factorial=(#W).factorial:=by
 have h1:=z1e W U hUW σ;have h2:=Nat.choose_mul_factorial_mul_factorial (card_le_card hUW)
 exact_mod_cast (by rw[h1];linarith :
  (Finset.univ.filter fun τ:W ≃ Fin #W=>
   ∀ u v:U,(τ ⟨u.1,hUW u.2⟩).val<(τ ⟨v.1,hUW v.2⟩).val↔(σ u).val<(σ v).val).card*
  (#U).factorial=(#W).factorial)
lemma z23 {α:Type*} [DecidableEq α] (W U:Finset α) (hUW:U⊆W)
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
     let f:W' → Fin #W':=fun y=>⟨(τ ⟨y.1,qme y.2⟩).val,by
      have w:τ ⟨y.1,qme y.2⟩≠τ ⟨x,p⟩:=
       fun h=>(mem_erase.mp y.2).1 (congrArg Subtype.val (τ.injective h))
      have hlt:=(τ ⟨y.1,qme y.2⟩).isLt;have hne':(τ ⟨y.1,qme y.2⟩).val≠#W - 1:=
       fun h=>w (Fin.ext (h.trans hv.symm))
      omega⟩
     have hf:Function.Injective f:=fun a b hab=>by
      have hv:(τ ⟨a.1,qme a.2⟩).val=(τ ⟨b.1,qme b.2⟩).val:=by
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
         qme (τ'.symm ⟨k.val,by have:=k.isLt;omega⟩).2⟩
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
  rw[t,← s];exact z22 W' U r σ
 rw[d,card_biUnion g,Nat.cast_sum,sum_mul]
 calc ∑ x∈W\U,((fiber x).card:ℚ)*(#U).factorial
     = ∑ _x∈W\U,((#W - 1).factorial:ℚ):=sum_congr rfl o
   _ = (#(W\U):ℚ)*(#W - 1).factorial:=by simp
   _ = (#W - #U:ℕ)*(#W - 1).factorial:=by rw[Finset.card_sdiff_of_subset hUW]
lemma z24 {α:Type*} [DecidableEq α] (W U:Finset α) (hUW:U⊆W)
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
 rw[← z23 W U hUW (σ.trans revU) hWpos];congr 2;refine Finset.card_nbij' (fun τ=>τ.trans revW) (fun τ=>τ.trans revW) ?_ ?_ ?_ ?_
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
lemma z25 {α:Type*} [DecidableEq α] (E W U:Finset α)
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
  have f:∀ k,τ1 (τ2.symm k)=k:=z18 _ e;ext w
  have:=f (τ2 w);simp only[Equiv.symm_apply_apply] at this
  exact (congrArg Fin.val this)
 rw[a,card_biUnion b,Nat.cast_sum,sum_mul]
 calc ∑ τ∈goodT,((fiber τ).card:ℚ)*(#W).factorial
     = ∑ _τ∈goodT,((#E).factorial:ℚ):=sum_congr rfl fun τ _ => z22 E W hWE τ
   _ = (#E).factorial*(goodT.card:ℚ):=by simp[mul_comm]
lemma z26 {α:Type*} [DecidableEq α]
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
   simp only[Bool.false_eq_true,↓reduceIte];rw[had,hae];have hLc:=z22 WL UL subset_union_left σL;have hRc:=z22 WR UR subset_union_left σR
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
   have hLc:=z23 WL UL subset_union_left σL hah;have hRc:=z24 WR UR subset_union_left σR hai;have had:goodL.card=(Finset.univ.filter fun τL:WL ≃ Fin #WL=>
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
lemma z27 {α:Type*} [DecidableEq α] {E:Finset α}
 {π:E ≃ Fin #E} {r1 r2:SRow α} {s1 t1 s2 t2:α}
 (h1P:r1.1⊆E) (h1Q:r1.2⊆E) (h2P:r2.1⊆E) (h2Q:r2.2⊆E)
 (hd1:Disjoint r1.1 r1.2) (hd2:Disjoint r2.1 r2.2)
 (himg1:z1c π r1 s1 t1) (himg2:z1c π r2 s2 t2)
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
lemma z28 {α:Type*} [DecidableEq α] {E:Finset α}
 {π:E ≃ Fin #E} {r1 r2 r3:SRow α} {s1 t1 s2 t2 s3 t3:α}
 (h1P:r1.1⊆E) (h1Q:r1.2⊆E) (h2P:r2.1⊆E) (h2Q:r2.2⊆E)
 (h3P:r3.1⊆E) (h3Q:r3.2⊆E)
 (hd1:Disjoint r1.1 r1.2) (hd2:Disjoint r2.1 r2.2) (hd3:Disjoint r3.1 r3.2)
 (himg1:z1c π r1 s1 t1) (himg2:z1c π r2 s2 t2) (himg3:z1c π r3 s3 t3)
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
 have a:=z27 h1P h1Q h2P h2Q hd1 hd2 himg1 himg2 hc12;have b:=z27 h1P h1Q h3P h3Q hd1 hd3 himg1 himg3 hc13;have c:=z27 h2P h2Q h3P h3Q hd2 hd3 himg2 himg3 hc23;have d:(π ⟨t1,h1Q himg1.2.1⟩).val<(π ⟨t3,h3Q himg3.2.1⟩).val:=lt_trans h12 h23;have e:(π ⟨s2,h2P himg2.1⟩).val<(π ⟨s1,h1P himg1.1⟩).val∧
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
lemma z29 {α:Type*} [DecidableEq α] {E:Finset α}
 {π:E ≃ Fin #E} {M:Finset (SRow α)}
 (hsub:∀ r∈M,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2∧#r.1=2∧#r.2=2)
 (hcross:z4 M) :
 (M.filter fun r=>∃ s t,z1c π r s t).card≤2:=by
 classical
 let hit:=M.filter fun r=>∃ s t,z1c π r s t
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
  have e:=hTh h1;have f:=hTh h2;have g:=mem_filter.mp e;have k:=mem_filter.mp f;have hp:=z27 (hsub r1 g.1).1 (hsub r1 g.1).2.1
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
 dsimp[tVal] at hb hc;rw[dif_pos e,dif_pos f] at hb;rw[dif_pos f,dif_pos hd] at hc;have ht:=z28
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
   · exact qme ht.2.2.2.2.1
   · rw[mem_singleton.mp hz];exact hh.1)
  (by rw[Finset.card_pair (mem_erase.mp ht.2.2.2.2.1).1,(hsub r3 he.1).2.2.2.1])).symm
 have hq:r2.2={t2,s1}:=(eq_of_subset_of_card_le
  (fun z hz=>by
   rcases mem_insert.mp hz with rfl | hz
   · exact hg.2.1
   · rw[mem_singleton.mp hz];exact qme ht.2.2.1)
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
def z2a {α:Type*} [DecidableEq α] {E:Finset α}
 (π:E ≃ Fin #E) (r r':SRow α):Prop:=
 ∃ s,∃ t,∃ s',∃ t',∃ (hsE:s∈E) (htE:t∈E) (hs'E:s' ∈E) (ht'E:t' ∈E),
  z1c π r s t∧z1c π r' s' t' ∧
  (π ⟨t,htE⟩).val<(π ⟨t',ht'E⟩).val∧(π ⟨s',hs'E⟩).val<(π ⟨s,hsE⟩).val
lemma z2b {α:Type*} [DecidableEq α] {E:Finset α} {F:Finset (SRow α)}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hne:∀ r∈F,r.1.Nonempty∧r.2.Nonempty)
 (hcross:z4 F) :
 ∑ r∈F,z5 r≤1 / 2:=
 zf hsub hcross (by norm_num) fun r hr=>
  zc (card_pos.mpr (hne r hr).1) (card_pos.mpr (hne r hr).2)
lemma z2c {α:Type*} [DecidableEq α] {E:Finset α} {F:Finset (SRow α)}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hsz:∀ r∈F,r.1.Nonempty∧r.2.Nonempty∧3≤#r.1+#r.2)
 (hcross:z4 F) :
 ∑ r∈F,z5 r≤3 / 8:=
 zf hsub hcross (by norm_num) fun r hr=>
  zd (card_pos.mpr (hsz r hr).1)
   (card_pos.mpr (hsz r hr).2.1) (hsz r hr).2.2
lemma z2d {α:Type*} [DecidableEq α] {E:Finset α} {F:Finset (SRow α)}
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
    have ⟨z,hz⟩:=(hcross r (qme hr) r0 hr0F (mem_erase.mp hr).1).1;have ⟨hz1,hz2⟩:=mem_inter.mp hz;rw[hy,mem_singleton] at hz2;exact hz2 ▸ hz1
   have b:∀ r∈F',x∈r.2:=fun r hr=>by
    have ⟨z,hz⟩:=(hcross r (qme hr) r0 hr0F (mem_erase.mp hr).1).2;have ⟨hz1,hz2⟩:=mem_inter.mp hz;rw[hx,mem_singleton] at hz1;exact hz1 ▸ hz2
   let E':=E\{x,y}
   have c:∀ r∈F',(r.1.erase y)⊆E' ∧(r.2.erase x)⊆E' ∧Disjoint (r.1.erase y) (r.2.erase x):=fun r hr=>by
    have d:=qme hr
    refine ⟨fun z hz=>mem_sdiff.mpr ⟨(hsub r d).1 (qme hz),by
     simp only[mem_insert,mem_singleton,not_or];exact ⟨fun h=>disjoint_left.mp (hsub r d).2.2 (qme hz) (h ▸ b r hr),
      (mem_erase.mp hz).1⟩⟩,
     fun z hz=>mem_sdiff.mpr ⟨(hsub r d).2.1 (qme hz),by
     simp only[mem_insert,mem_singleton,not_or];exact ⟨(mem_erase.mp hz).1,
      fun h=>disjoint_right.mp (hsub r d).2.2 (qme hz) (h ▸ a r hr)⟩⟩,
     Disjoint.mono (erase_subset _ _) (erase_subset _ _) (hsub r d).2.2⟩
   let G:=F'.image fun r=>(r.1.erase y,r.2.erase x)
   have e:Set.InjOn (fun r:SRow α=>(r.1.erase y,r.2.erase x)) (F':Set (SRow α)):=by
    intro r1 h1 r2 h2 heq;have f:r1.1.erase y=r2.1.erase y:=congrArg Prod.fst heq;have j:r1.2.erase x=r2.2.erase x:=congrArg Prod.snd heq;exact Prod.ext
     (by rw[← insert_erase (a r1 h1),← insert_erase (a r2 h2),f])
     (by rw[← insert_erase (b r1 h1),← insert_erase (b r2 h2),j])
   have k:z4 G:=by
    intro g1 hg1 g2 hg2 hne_g;rcases mem_image.mp hg1 with ⟨r1,hr1,rfl⟩;rcases mem_image.mp hg2 with ⟨r2,hr2,rfl⟩
    have l:r1≠ r2:=fun h=>hne_g (by subst h;rfl)
    have ⟨hc1,hc2⟩:=hcross r1 (qme hr1) r2 (qme hr2) l
    constructor
    · rcases hc1 with ⟨z,hz⟩;have ⟨hz1,hz2⟩:=mem_inter.mp hz
      refine ⟨z,mem_inter.mpr ⟨mem_erase.mpr ⟨fun h=>disjoint_right.mp (hsub r2 (qme hr2)).2.2 hz2 (h ▸ a r2 hr2),hz1⟩,
       mem_erase.mpr ⟨fun h=>disjoint_left.mp (hsub r1 (qme hr1)).2.2 hz1 (h ▸ b r1 hr1),hz2⟩⟩⟩
    · rcases hc2 with ⟨z,hz⟩;have ⟨hz2,hz1⟩:=mem_inter.mp hz
      refine ⟨z,mem_inter.mpr ⟨mem_erase.mpr ⟨fun h=>disjoint_right.mp (hsub r1 (qme hr1)).2.2 hz1 (h ▸ a r1 hr1),hz2⟩,
       mem_erase.mpr ⟨fun h=>disjoint_left.mp (hsub r2 (qme hr2)).2.2 hz2 (h ▸ b r2 hr2),hz1⟩⟩⟩
   by_cases ha:∀ g∈G,g.1.Nonempty∧g.2.Nonempty
   · have hsum_F': ∑ r∈F',z5 r=(1 / 4:ℚ)* ∑ g∈G,z5 g:=by
      rw[sum_image e,mul_sum];refine sum_congr rfl fun r hr=>?_;dsimp[z5];rw[card_erase_of_mem (a r hr),card_erase_of_mem (b r hr)];have hpc:1≤#r.1:=card_pos.mpr ⟨y,a r hr⟩;have hqc:1≤#r.2:=card_pos.mpr ⟨x,b r hr⟩
      rw[show #r.1+#r.2=(#r.1 - 1+(#r.2 - 1))+2 by omega,pow_add];norm_num
     have hG_le: ∑ g∈G,z5 g≤1 / 2:=
      z2b (fun g hg=>by rcases mem_image.mp hg with ⟨r,hr,rfl⟩;exact c r hr) ha k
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
     have s:=qme hr1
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
   exact z2c hsub (fun r hr=>by
    have hp:=card_pos.mpr (hne r hr).1;have hq:=card_pos.mpr (hne r hr).2;refine ⟨(hne r hr).1,(hne r hr).2,?_⟩
    by_contra hlt;have:#r.1=1∧#r.2=1:=by omega
    exact v r hr this.1 this.2) hcross
lemma z2e {α:Type*} [DecidableEq α] (P Q:Finset α) (hd:Disjoint P Q)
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
   (∀ x:P',(σ ⟨x.1,Finset.mem_union_left _ (qme x.2)⟩).val<#P - 1)∧
   (∀ y:Q',#P+1≤(σ ⟨y.1,Finset.mem_union_right _ (qme y.2)⟩).val):=by
   intro σ hts hP hQ
   let S1:=P'.attach.image fun x=>σ ⟨x.1,Finset.mem_union_left _ (qme x.2)⟩
   let S2:=Q'.attach.image fun y=>σ ⟨y.1,Finset.mem_union_right _ (qme y.2)⟩
   have l:#S1=#P - 1:=by
    have n:Function.Injective (fun x:P' =>σ ⟨x.1,Finset.mem_union_left _ (qme x.2)⟩):=
     fun a b h=>Subtype.ext (congrArg (fun z:U=>z.1) (σ.injective h))
    rw[card_image_of_injective _ n,card_attach,c]
   have o:#S2=#Q - 1:=by
    have n:Function.Injective (fun y:Q' =>σ ⟨y.1,Finset.mem_union_right _ (qme y.2)⟩):=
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
   refine ⟨he,hf,fun x=>by have:=hP x.1 x.2 (Finset.mem_union_left _ (qme x.2));omega,
    fun y=>by have:=hQ y.1 y.2 (Finset.mem_union_right _ (qme y.2));omega⟩
  refine Finset.card_bij (t:=Finset.univ)
   (fun σ hσ=>
    (Equiv.ofBijective
     (fun x:P' =>⟨(σ ⟨x.1,Finset.mem_union_left _ (qme x.2)⟩).val,by
      rw[c];exact (g σ (mem_filter.mp hσ).2.1 (mem_filter.mp hσ).2.2.1 (mem_filter.mp hσ).2.2.2).2.2.1 x⟩)
     ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h=>Subtype.ext (congrArg (fun z:U=>z.1) (σ.injective (Fin.ext (congrArg (fun k:Fin #P' =>k.val) h)))),by simp⟩),
     Equiv.ofBijective
      (fun y:Q' =>⟨(σ ⟨y.1,Finset.mem_union_right _ (qme y.2)⟩).val - (#P+1),by
       have:=(g σ (mem_filter.mp hσ).2.1 (mem_filter.mp hσ).2.2.1 (mem_filter.mp hσ).2.2.2).2.2.2 y
       have:=(σ ⟨y.1,Finset.mem_union_right _ (qme y.2)⟩).isLt;omega⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
       ⟨fun a b h=>by
        have hg:=(g σ (mem_filter.mp hσ).2.1 (mem_filter.mp hσ).2.2.1 (mem_filter.mp hσ).2.2.2).2.2.2;have ha:=hg a;have hb:=hg b;have hv:(σ ⟨a.1,_⟩).val - (#P+1)=(σ ⟨b.1,_⟩).val - (#P+1):=congrArg (fun k:Fin #Q' =>k.val) h;have hh:(σ ⟨a.1,Finset.mem_union_right _ (qme a.2)⟩).val=
         (σ ⟨b.1,Finset.mem_union_right _ (qme b.2)⟩).val:=by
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
        ⟨(eP.symm ⟨k.val,by omega⟩).1,Finset.mem_union_left _ (qme (eP.symm ⟨k.val,by omega⟩).2)⟩
       else
        ⟨(eQ.symm ⟨k.val - (#P+1),by have:=k.isLt;omega⟩).1,
         Finset.mem_union_right _ (qme (eQ.symm ⟨k.val - (#P+1),by have:=k.isLt;omega⟩).2)⟩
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
lemma z2f {α:Type*} [DecidableEq α] (E:Finset α) (r:SRow α)
 (h1:r.1⊆E) (h2:r.2⊆E) (hd:Disjoint r.1 r.2)
 {s t:α} (hs:s∈r.1) (ht:t∈r.2) :
 ((Finset.univ.filter fun π:E ≃ Fin #E=>z1c π r s t).card:ℚ)*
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
 have f:(Finset.univ.filter fun π:E ≃ Fin #E=>z1c π r s t)=goodS.biUnion fiber:=by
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
    exact ⟨hs,ht,h1 hs,h2 ht,(j _ _).mpr hts,fun x hx hxE=>(j _ _).mpr (hP x hx (Finset.mem_union_left _ (qme hx))),
     fun y hy hyE=>(j _ _).mpr (hQ y hy (Finset.mem_union_right _ (qme hy)))⟩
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
  rw[sum_mul,sum_congr rfl fun σ _ => z22 E U c σ];simp only[sum_const,nsmul_eq_mul,goodS];rw[z2e r.1 r.2 hd hs ht];ring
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
lemma z30 {α:Type*} [DecidableEq α] (E:Finset α) (F:Finset (SRow α))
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
  z19 #r.1 #r.2 #SP #SQ+
   (if nestFlag r' =true then
    (1 / 2:ℚ)*z19 #r.1 #r.2 #SP #SQ*
     ((#SP:ℚ)*(#SQ:ℚ) / (((#r.1+#SP:ℕ):ℚ)*((#r.2+#SQ:ℕ):ℚ)))
   else 0)≤ B) :
 let U:=r.1∪r.2
 have c:U⊆E:=union_subset (hsub r hrF).1 (hsub r hrF).2.1
 let agrees:(E ≃ Fin #E)→ Prop:=fun π=>
  ∀ u v:U,(π ⟨u.1,c u.2⟩).val<(π ⟨v.1,c v.2⟩).val↔(σ u).val<(σ v).val
 let nonint:=F.filter fun r' =>r' ≠ r∧(r'.1\U∪r'.2\U).Nonempty
 let Ω:=Finset.univ.filter agrees
 ((Ω.filter fun π=>∃ r' ∈nonint,z1b π r').card:ℚ)+
  (1 / 2:ℚ)* ∑ r' ∈nonint.filter (fun r' =>nestFlag r' =true),
   ((Ω.filter fun π=>z2a π r r').card:ℚ)≤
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
  have n:t∉r.1.erase s:=fun h=>disjoint_left.mp hd (qme h) ht
  rw[show UL=insert t (r.1.erase s) by ext x;simp[UL],card_insert_of_notMem n,card_erase_of_mem hs]
  have:=card_pos.mpr ⟨s,hs⟩;omega
 have o:#UR=#r.2:=by
  have p:s∉r.2.erase t:=fun h=>disjoint_right.mp hd (qme h) hs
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
 have ho:∀ π∈Ω,∀ r' ∈nonint,z1b π r' → r' ∈compat:=fun π hπ r' hr' hsep=>by
  have hp:=(mem_filter.mp hr');have hq:=(mem_filter.mp hπ).2;have himg_π:z1c π r s t:=⟨hs,ht,c (Finset.mem_union_left _ hs),c (Finset.mem_union_right _ ht),
   (hq _ _).mpr hts,fun x hx hxE=>(hq ⟨x,Finset.mem_union_left _ (qme hx)⟩ _).mpr (hPσ x hx _),
   fun y hy hyE=>(hq _ ⟨y,Finset.mem_union_right _ (qme hy)⟩).mpr (hQσ y hy _)⟩
  have hc:=hcross r' hp.1 r hrF hp.2.1
  have hz:=z21 (hsub r hrF).1 (hsub r hrF).2.1 (hsub r' hp.1).1 (hsub r' hp.1).2.1 himg_π hsep hc.1 (by simpa[inter_comm] using hc.2)
  exact mem_filter.mpr ⟨hr',hz⟩
 have haa:∀ π∈Ω,∀ r' ∈nonint,z2a π r r' → r' ∈compat:=fun π hπ r' hr' hnest=>by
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
  ((Ω.filter fun π=>z1b π r').card:ℚ)≤
  (Ω.card:ℚ)*(z19 #r.1 #r.2 #(r'.1\U) #(r'.2\U)*z6 (r'.1\U,r'.2\U)):=by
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
  have hau:Ω.filter (fun π=>z1b π r')⊆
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
       · exact le_of_lt ((hq ⟨x,Finset.mem_union_left _ (qme hxP)⟩ _).mpr (hPσ x hxP _))
       · exact le_of_eq (congrArg (fun z:E=>(π z).val) (Subtype.ext (mem_singleton.mp hxt)))
      exact lt_of_le_of_lt hay (hsep t hav y (mem_sdiff.mp hyS).1 (c (Finset.mem_union_right _ ht)) hyE)
    · have haz:(π ⟨s,c (Finset.mem_union_left _ hs)⟩).val≤(π ⟨y,hyE⟩).val:=by
       rcases mem_union.mp hh with hys | hyQ
       · exact le_of_eq (congrArg (fun z:E=>(π z).val) (Subtype.ext (mem_singleton.mp hys).symm))
       · exact le_of_lt ((hq _ ⟨y,Finset.mem_union_right _ (qme hyQ)⟩).mpr (hQσ y hyQ _))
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
  have hbb:=z25 E W (UL∪UR) hUW hWE σ'
   (fun τ=>∀ x∈WL,∀ y∈WR,∀ (hx:x∈W) (hy:y∈W),(τ ⟨x,hx⟩).val<(τ ⟨y,hy⟩).val)
  have hbc:=z26 UL UR SP SQ f hdS hao hap haq har σ' hσ'_sep false (by simp) (by simp)
  simp only[Bool.false_eq_true,↓reduceIte,IsEmpty.forall_iff,and_true] at hbc;have hΩc:(Ω.card:ℚ)*(#U).factorial=(#E).factorial:=z22 E U c σ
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
  have hsub_card:((Ω.filter fun π=>z1b π r').card:ℚ)≤
   ((Finset.univ.filter fun π:E ≃ Fin #E=>
    (∀ u v:(UL∪UR:Finset α),(π ⟨u.1,hWE (hUW u.2)⟩).val<(π ⟨v.1,hWE (hUW v.2)⟩).val↔(σ' u).val<(σ' v).val)∧
    ∃ τ:W ≃ Fin #W,(∀ x∈WL,∀ y∈WR,∀ (hx:x∈W) (hy:y∈W),(τ ⟨x,hx⟩).val<(τ ⟨y,hy⟩).val)∧
     ∀ x y:W,(π ⟨x.1,hWE x.2⟩).val<(π ⟨y.1,hWE y.2⟩).val↔(τ x).val<(τ y).val).card:ℚ):=by
   exact_mod_cast card_le_card hau
  have hbj:(0:ℚ)< Nat.choose (#r.1+#r.2+#SP+#SQ) (#r.1+#SP):=by exact_mod_cast Nat.choose_pos (by omega)
  have hbk:(0:ℚ)< Nat.choose (#SP+#SQ) #SP:=by exact_mod_cast Nat.choose_pos (by omega)
  have hbl:((#WL).factorial:ℚ)*(#WR).factorial*(#U).factorial=
   (#W).factorial*((#r.1).factorial*(#r.2).factorial)*
   (z19 #r.1 #r.2 #SP #SQ*z6 (SP,SQ)):=by
   rw[hbd,hbe];dsimp[z19,z6];field_simp[hbj.ne',hbk.ne']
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
   (Ω.card:ℚ)*(z19 #r.1 #r.2 #SP #SQ*z6 (SP,SQ)):=by
   have hbn:(0:ℚ)<(#W).factorial*(#U).factorial*((#r.1).factorial*(#r.2).factorial):=by positivity
   apply mul_right_cancel₀ hbn.ne'
   calc _ = (((Finset.univ.filter _).card:ℚ)*(#W).factorial)*((#r.1).factorial*(#r.2).factorial)*(#U).factorial:=by ring
     _ = (#E).factorial*(((Finset.univ.filter _).card:ℚ)*((#UL).factorial*(#UR).factorial))*(#U).factorial:=by
           rw[hbb,l,o];ring
     _ = (#E).factorial*((#WL).factorial*(#WR).factorial*(#U).factorial):=by rw[hbc];ring
     _ = ((#E).factorial)*((#W).factorial*((#r.1).factorial*(#r.2).factorial)*(z19 #r.1 #r.2 #SP #SQ*z6 (SP,SQ))):=by
           rw[hbl]
     _ = (Ω.card:ℚ)*(z19 #r.1 #r.2 #SP #SQ*z6 (SP,SQ))*((#W).factorial*(#U).factorial*((#r.1).factorial*(#r.2).factorial)):=by
           rw[← hΩc];ring
  linarith
 have hbo:∀ r' ∈compat,nestFlag r' =true→
  ((Ω.filter fun π=>z2a π r r').card:ℚ)≤
  (Ω.card:ℚ)*(z19 #r.1 #r.2 #(r'.1\U) #(r'.2\U)*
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
    have hbp:(Ω.filter fun π=>z2a π r r').card≤
     (Finset.univ.filter fun π:E ≃ Fin #E=>
      (∀ u v:(UL∪UR:Finset α),(π ⟨u.1,hWE (hUW u.2)⟩).val<(π ⟨v.1,hWE (hUW v.2)⟩).val↔(σ' u).val<(σ' v).val)∧
      ∃ τ:W ≃ Fin #W,Pnest τ∧
       ∀ x y:W,(π ⟨x.1,hWE x.2⟩).val<(π ⟨y.1,hWE y.2⟩).val↔(τ x).val<(τ y).val).card:=by
     let swapNest:(E ≃ Fin #E)→(E ≃ Fin #E):=fun π=>
      if h:∃ s',∃ t',∃ (hs'E:s' ∈E) (ht'E:t' ∈E),z1c π r' s' t' ∧
       (π ⟨t,c (Finset.mem_union_right _ ht)⟩).val<(π ⟨t',ht'E⟩).val∧
       (π ⟨s',hs'E⟩).val<(π ⟨s,c (Finset.mem_union_left _ hs)⟩).val then
       π.trans (Equiv.swap (π ⟨h.choose,h.choose_spec.choose_spec.choose⟩) (π ⟨h.choose_spec.choose,h.choose_spec.choose_spec.choose_spec.choose⟩))
      else π
     have hbq:∀ (π:E ≃ Fin #E) s' t' (hs'E:s' ∈E) (ht'E:t' ∈E),z1c π r' s' t' →
      ∀ s2 t2 (hs2E:s2∈E) (ht2E:t2∈E),z1c π r' s2 t2→ s' =s2∧t' =t2:=by
      intro π s' t' _ _ h1 s2 t2 _ _ h2
      constructor
      · by_contra hne;have ha:=h1.2.2.2.2.2.1 s2 (mem_erase.mpr ⟨Ne.symm hne,h2.1⟩) ((hsub r' ham).1 h2.1);have hb:=h2.2.2.2.2.2.1 s' (mem_erase.mpr ⟨hne,h1.1⟩) ((hsub r' ham).1 h1.1);exact lt_asymm (lt_trans ha h1.2.2.2.2.1) (lt_trans hb h2.2.2.2.2.1)
      · by_contra hne;have ha:=h1.2.2.2.2.2.2 t2 (mem_erase.mpr ⟨Ne.symm hne,h2.2.1⟩) ((hsub r' ham).2.1 h2.2.1);have hb:=h2.2.2.2.2.2.2 t' (mem_erase.mpr ⟨hne,h1.2.1⟩) ((hsub r' ham).2.1 h1.2.1);exact lt_asymm (lt_trans h1.2.2.2.2.1 ha) (lt_trans h2.2.2.2.2.1 hb)
     have hbr:∀ π∈Ω,z2a π r r' →
      ∃ s',∃ t',∃ (hs'E:s' ∈E) (ht'E:t' ∈E),z1c π r' s' t' ∧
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
     have hbs:∀ (π:E ≃ Fin #E),π∈Ω→∀ s' t' (hs'E:s' ∈E) (ht'E:t' ∈E),z1c π r' s' t' →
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
        dsimp[swapNest];rw[dif_pos ⟨s',t',hs'E,ht'E,himg',htlt,hslt⟩];have hbv:∃ s',∃ t',∃ (hs'E:s' ∈E) (ht'E:t' ∈E),z1c π r' s' t' ∧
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
           · exact le_of_lt ((hq ⟨x,j ▸ Finset.mem_union_left _ q⟩ ⟨t,Finset.mem_union_right _ ht⟩).mpr (hPσ x hxP (Finset.mem_union_left _ (qme hxP))))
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
           · exact le_of_lt ((hq ⟨s,Finset.mem_union_left _ hs⟩ ⟨y,Finset.mem_union_right _ (qme hyQ)⟩).mpr (hQσ y hyQ (Finset.mem_union_right _ (qme hyQ))))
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
           · exact lt_trans ((hq ⟨x,Finset.mem_union_left _ (qme hxP)⟩ ⟨t,Finset.mem_union_right _ ht⟩).mpr (hPσ x hxP (Finset.mem_union_left _ (qme hxP)))) htlt
           · rw[show (⟨x,c (j ▸ Finset.mem_union_left _ q)⟩:E)=⟨t,c (Finset.mem_union_right _ ht)⟩ from Subtype.ext (mem_singleton.mp hxt)];exact htlt
         · have hbz:π ⟨x,hWE hxW⟩≠π ⟨s',hs'E⟩:=fun h=>hne (congrArg (fun z:E=>z.1) (π.injective h))
           have hca:π ⟨x,hWE hxW⟩≠π ⟨t',ht'E⟩:=fun h=>by
            have he:x=t':=congrArg (fun z:E=>z.1) (π.injective h);exact disjoint_left.mp (hsub r' ham).2.2 (mem_sdiff.mp hxSP).1 (he ▸ himg'.2.1)
           rw[show π' ⟨x,hWE hxW⟩=π ⟨x,hWE hxW⟩ from Equiv.swap_apply_of_ne_of_ne hbz hca];exact himg'.2.2.2.2.2.1 x (mem_erase.mpr ⟨hne,(mem_sdiff.mp hxSP).1⟩) (hWE hxW)
        have hch:(WL.erase s').attach.image (fun x=>τ ⟨x.1,Finset.mem_union_left _ (qme x.2)⟩)⊆
         Finset.univ.filter fun k:Fin #W=>k.val<(τ ⟨s',hx⟩).val:=fun k hk=>by
         rcases mem_image.mp hk with ⟨x,_,rfl⟩;exact mem_filter.mpr ⟨mem_univ _,hle x.1 (qme x.2) _ (mem_erase.mp x.2).1⟩
        have hc1:=card_le_card hch;have hba:Function.Injective (fun x:(WL.erase s')=>τ ⟨x.1,Finset.mem_union_left _ (qme x.2)⟩):=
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
           · exact lt_trans hslt ((hq ⟨s,Finset.mem_union_left _ hs⟩ ⟨y,Finset.mem_union_right _ (qme hyQ)⟩).mpr (hQσ y hyQ (Finset.mem_union_right _ (qme hyQ))))
         · have hbz:π ⟨y,hWE hyW⟩≠π ⟨s',hs'E⟩:=fun h=>by
            have he:y=s':=congrArg (fun z:E=>z.1) (π.injective h);exact disjoint_right.mp (hsub r' ham).2.2 (mem_sdiff.mp hySQ).1 (he ▸ himg'.1)
           have hca:π ⟨y,hWE hyW⟩≠π ⟨t',ht'E⟩:=fun h=>hne (congrArg (fun z:E=>z.1) (π.injective h));rw[show π' ⟨y,hWE hyW⟩=π ⟨y,hWE hyW⟩ from Equiv.swap_apply_of_ne_of_ne hbz hca];exact himg'.2.2.2.2.2.2 y (mem_erase.mpr ⟨hne,(mem_sdiff.mp hySQ).1⟩) (hWE hyW)
        have hcs:WL.attach.image (fun x=>τ ⟨x.1,Finset.mem_union_left _ x.2⟩)⊆
         Finset.univ.filter fun k:Fin #W=>k.val<(τ ⟨t',hy⟩).val:=fun k hk=>by
         rcases mem_image.mp hk with ⟨x,_,rfl⟩;exact mem_filter.mpr ⟨mem_univ _,(hτ_ord ⟨x.1,_⟩ ⟨t',hy⟩).mp (hax x.1 x.2 t' (Finset.mem_union_right _ hdv) _ _)⟩
        have hct:=card_le_card hcs;have hWLi:Function.Injective (fun x:WL=>τ ⟨x.1,Finset.mem_union_left _ x.2⟩):=fun a b h=>Subtype.ext (congrArg (fun z:W=>z.1) (τ.injective h));rw[card_image_of_injective _ hWLi,card_attach] at hct;have hcw:Disjoint (Finset.univ.filter fun k:Fin #W=>k.val≤(τ ⟨t',hy⟩).val)
         ((WR.erase t').attach.image fun y=>τ ⟨y.1,Finset.mem_union_right _ (qme y.2)⟩):=
         disjoint_left.mpr fun k hk1 hk2=>by
          rcases mem_image.mp hk2 with ⟨y,_,rfl⟩;have hcx:=hge y.1 (qme y.2)
           (Finset.mem_union_right _ (qme y.2)) (mem_erase.mp y.2).1
          have hcy:(τ ⟨y.1,Finset.mem_union_right _ (qme y.2)⟩).val≤(τ ⟨t',hy⟩).val:=
           (mem_filter.mp hk1).2
          exact not_le_of_gt hcx hcy
        have hcu:=Finset.card_le_univ ((Finset.univ.filter fun k:Fin #W=>k.val≤(τ ⟨t',hy⟩).val)∪
         ((WR.erase t').attach.image fun y=>τ ⟨y.1,Finset.mem_union_right _ (qme y.2)⟩))
        have hcm:Function.Injective (fun y:WR.erase t' =>τ ⟨y.1,Finset.mem_union_right _ (qme y.2)⟩):=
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
       z1c π r' s' t' →
       (π ⟨t,c (Finset.mem_union_right _ ht)⟩).val<(π ⟨t',ht'E⟩).val→
       (π ⟨s',hs'E⟩).val<(π ⟨s,c (Finset.mem_union_left _ hs)⟩).val→
       (∀ x∈SP,∀ (hx:x∈E),(swapNest π ⟨x,hx⟩).val≤(swapNest π ⟨s',hs'E⟩).val)∧
       (∀ y∈SQ,∀ (hy:y∈E),(swapNest π ⟨t',ht'E⟩).val≤(swapNest π ⟨y,hy⟩).val)∧
       (∀ x (hx:x∈E),swapNest π ⟨x,hx⟩=Equiv.swap (π ⟨s',hs'E⟩) (π ⟨t',ht'E⟩) (π ⟨x,hx⟩)):=by
       intro π _ s' t' hs'E ht'E hi' htl' hsl'
       have hsw:∀ x (hx:x∈E),swapNest π ⟨x,hx⟩=Equiv.swap (π ⟨s',hs'E⟩) (π ⟨t',ht'E⟩) (π ⟨x,hx⟩):=fun x hx=>by
        have hbv:∃ s',∃ t',∃ (hs'E:s' ∈E) (ht'E:t' ∈E),z1c π r' s' t' ∧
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
    have hbb:=z25 E W (UL∪UR) hUW hWE σ' Pnest;have hbc:=z26 UL UR SP SQ f hdS hao hap haq har σ' hσ'_sep true
     (fun _ => card_pos.mpr hes.1) (fun _ => card_pos.mpr hes.2)
    simp only[↓reduceIte] at hbc;have hΩc:(Ω.card:ℚ)*(#U).factorial=(#E).factorial:=z22 E U c σ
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
     (z19 #r.1 #r.2 #SP #SQ*((#SP:ℚ)*(#SQ:ℚ) / (((#r.1+#SP:ℕ):ℚ)*((#r.2+#SQ:ℕ):ℚ)))*z6 (SP,SQ)):=by
     dsimp[z19,z6];field_simp[hbj.ne',hbk.ne',hWLq.ne',hWRq.ne']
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
    have hsub_q:((Ω.filter fun π=>z2a π r r').card:ℚ)≤
     ((Finset.univ.filter fun π:E ≃ Fin #E=>
      (∀ u v:(UL∪UR:Finset α),(π ⟨u.1,hWE (hUW u.2)⟩).val<(π ⟨v.1,hWE (hUW v.2)⟩).val↔(σ' u).val<(σ' v).val)∧
      ∃ τ:W ≃ Fin #W,Pnest τ∧
       ∀ x y:W,(π ⟨x.1,hWE x.2⟩).val<(π ⟨y.1,hWE y.2⟩).val↔(τ x).val<(τ y).val).card:ℚ):=by exact_mod_cast hbp
    have hbm:((Finset.univ.filter fun π:E ≃ Fin #E=>
     (∀ u v:(UL∪UR:Finset α),(π ⟨u.1,hWE (hUW u.2)⟩).val<(π ⟨v.1,hWE (hUW v.2)⟩).val↔(σ' u).val<(σ' v).val)∧
     ∃ τ:W ≃ Fin #W,Pnest τ∧
      ∀ x y:W,(π ⟨x.1,hWE x.2⟩).val<(π ⟨y.1,hWE y.2⟩).val↔(τ x).val<(τ y).val).card:ℚ)=
     (Ω.card:ℚ)*(z19 #r.1 #r.2 #SP #SQ*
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
   have hemp:Ω.filter (fun π=>z2a π r r')=∅:=by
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
   have hs3:0≤ z19 #r.1 #r.2 #(r'.1\U) #(r'.2\U):=by dsimp[z19];positivity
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
 have hunion_le:((Ω.filter fun π=>∃ r' ∈nonint,z1b π r').card:ℚ)≤
  ∑ r' ∈compat,((Ω.filter fun π=>z1b π r').card:ℚ):=by
  have hen:Ω.filter (fun π=>∃ r' ∈nonint,z1b π r')⊆compat.biUnion fun r' =>Ω.filter fun π=>z1b π r':=by
   intro π hπ;rcases (mem_filter.mp hπ) with ⟨hπΩ,r',hr',hsep⟩;exact mem_biUnion.mpr ⟨r',ho π hπΩ r' hr' hsep,mem_filter.mpr ⟨hπΩ,hsep⟩⟩
  exact_mod_cast le_trans (card_le_card hen) Finset.card_biUnion_le
 have heo: ∑ r' ∈nonint.filter (fun r' =>nestFlag r' =true),((Ω.filter fun π=>z2a π r r').card:ℚ)=
  ∑ r' ∈compat.filter (fun r' =>nestFlag r' =true),((Ω.filter fun π=>z2a π r r').card:ℚ):=by
  symm;refine sum_subset (Finset.filter_subset_filter _ (filter_subset _ _)) fun r' hr' hnc=>?_
  have hep:=(mem_filter.mp hr').1
  have:Ω.filter (fun π=>z2a π r r')=∅:=Finset.filter_eq_empty_iff.mpr fun π hπ hn=>
   hnc (mem_filter.mpr ⟨haa π hπ r' hep hn,(mem_filter.mp hr').2⟩)
  rw[this,card_empty,Nat.cast_zero]
 rw[heo]
 calc _≤ ∑ r' ∈compat,((Ω.filter fun π=>z1b π r').card:ℚ)+
          (1 / 2:ℚ)* ∑ r' ∈compat,(if nestFlag r' =true then ((Ω.filter fun π=>z2a π r r').card:ℚ) else 0):=by
            rw[← sum_filter];linarith
   _ = ∑ r' ∈compat,(((Ω.filter fun π=>z1b π r').card:ℚ)+
          if nestFlag r' =true then (1 / 2:ℚ)*((Ω.filter fun π=>z2a π r r').card:ℚ) else 0):=by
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
lemma z31 {N:ℕ} (hN:0< N) (x:ZMod N) (hx:2*x=0) :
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
lemma z32 {N:ℕ} (hN:0< N) {A:Finset (ZMod N)} (hA:IsValidMod A)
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
  z31 hN _ (by linear_combination a.2.2.2 - b.2.2.2)
 have f:(p1.1 - p1.2) - (p3.1 - p3.2)=0∨
  (N % 2=0∧(p1.1 - p1.2) - (p3.1 - p3.2)=((N / 2:ℕ):ZMod N)):=
  z31 hN _ (by linear_combination a.2.2.2 - c.2.2.2)
 rcases e with h | ⟨_,h2⟩
 · have ⟨ha,hb⟩:=z16 hA hinj a.1 a.2.1 b.1 b.2.1 a.2.2.1 (sub_eq_zero.mp h);exact h12 (Prod.ext ha hb)
 · rcases f with h | ⟨_,h3' ⟩
   · have ⟨ha,hb⟩:=z16 hA hinj a.1 a.2.1 c.1 c.2.1 a.2.2.1 (sub_eq_zero.mp h);exact h13 (Prod.ext ha hb)
   · have g:p2.1 - p2.2=p3.1 - p3.2:=by linear_combination h3' - h2
     have ⟨ha,hb⟩:=z16 hA hinj b.1 b.2.1 c.1 c.2.1 b.2.2.1 g;exact h23 (Prod.ext ha hb)
lemma z33 {p q:ℕ} (hp:1≤ p) (hq:1≤ q) (h3:3≤ p∨3≤ q) :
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
lemma z34 {α:Type*} [DecidableEq α] (E:Finset α) (F:Finset (SRow α))
 (hsub:∀ r' ∈F,r'.1⊆E∧r'.2⊆E∧Disjoint r'.1 r'.2)
 (hcross:z4 F)
 (r:SRow α) (hrF:r∈F) (s t:α) (hs:s∈r.1) (ht:t∈r.2)
 (nestFlag:SRow α→ Bool) (B:ℚ) (hB0:0≤ B)
 (hB:∀ r' ∈F,r' ≠ r→ r'.1∩r.2={t}→ r'.2∩r.1={s}→
  let SP:=r'.1\(r.1∪r.2);let SQ:=r'.2\(r.1∪r.2)
  (SP∪SQ).Nonempty→
  z19 #r.1 #r.2 #SP #SQ+
   (if nestFlag r' =true then
    (1 / 2:ℚ)*z19 #r.1 #r.2 #SP #SQ*
     ((#SP:ℚ)*(#SQ:ℚ) / (((#r.1+#SP:ℕ):ℚ)*((#r.2+#SQ:ℕ):ℚ)))
   else 0)≤ B) :
 let U:=r.1∪r.2
 let nonint:=F.filter fun r' =>r' ≠ r∧(r'.1\U∪r'.2\U).Nonempty
 let imgSet:=Finset.univ.filter fun π:E ≃ Fin #E=>z1c π r s t
 ((imgSet.filter fun π=>∃ r' ∈nonint,z1b π r').card:ℚ)+
  (1 / 2:ℚ)* ∑ r' ∈nonint.filter (fun r' =>nestFlag r' =true),
   ((imgSet.filter fun π=>z2a π r r').card:ℚ)≤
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
     (g _ _).mpr hts,fun x hx hxE=>(g _ _).mpr (hP x hx (Finset.mem_union_left _ (qme hx))),
     fun y hy hyE=>(g _ _).mpr (hQ y hy (Finset.mem_union_right _ (qme hy)))⟩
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
 rw[show ((imgSet.filter fun π=>∃ r' ∈nonint,z1b π r').card:ℚ)=
  ∑ σ∈goodS,(((fiber σ).filter fun π=>∃ r' ∈nonint,z1b π r').card:ℚ) by
  convert hh (fun π=>∃ r' ∈nonint,z1b π r'),
  show (imgSet.card:ℚ)= ∑ σ∈goodS,((fiber σ).card:ℚ) by
   rw[e,card_biUnion j,Nat.cast_sum]]
 have hi: ∑ r' ∈nonint.filter (fun r' =>nestFlag r' =true),((imgSet.filter fun π=>z2a π r r').card:ℚ)=
  ∑ σ∈goodS,∑ r' ∈nonint.filter (fun r' =>nestFlag r' =true),(((fiber σ).filter fun π=>z2a π r r').card:ℚ):=by
  calc _ = ∑ r' ∈nonint.filter (fun r' =>nestFlag r' =true),∑ σ∈goodS,(((fiber σ).filter fun π=>z2a π r r').card:ℚ):=
            sum_congr rfl fun r' _ => by convert hh (fun π=>z2a π r r')
    _ = _:=sum_comm
 rw[hi,mul_sum,← sum_add_distrib,mul_sum]
 exact sum_le_sum fun σ hσ=>by
  have ⟨hts,hP,hQ⟩:=(mem_filter.mp hσ).2;exact z30 E F hsub hcross r hrF s t hs ht σ hts hP hQ nestFlag B hB0 hB
lemma z35 {α:Type*} [DecidableEq α] {E:Finset α} {π:E ≃ Fin #E} {r:SRow α}
 {s1 t1 s2 t2:α} (h1:z1c π r s1 t1) (h2:z1c π r s2 t2):s1=s2∧t1=t2:=by
 constructor
 · by_contra hne;have ha:=h1.2.2.2.2.2.1 s2 (mem_erase.mpr ⟨Ne.symm hne,h2.1⟩) h2.2.2.1;have hb:=h2.2.2.2.2.2.1 s1 (mem_erase.mpr ⟨hne,h1.1⟩) h1.2.2.1;exact lt_asymm (lt_trans ha h1.2.2.2.2.1) (lt_trans hb h2.2.2.2.2.1)
 · by_contra hne;have ha:=h1.2.2.2.2.2.2 t2 (mem_erase.mpr ⟨Ne.symm hne,h2.2.1⟩) h2.2.2.2.1;have hb:=h2.2.2.2.2.2.2 t1 (mem_erase.mpr ⟨hne,h1.2.1⟩) h1.2.2.2.1;exact lt_asymm (lt_trans h1.2.2.2.2.1 ha) (lt_trans h2.2.2.2.2.1 hb)
lemma z36 {α:Type*} [DecidableEq α] {E:Finset α} {π:E ≃ Fin #E}
 {r r':SRow α} {s t:α}
 (hr1:r.1⊆E) (hr2:r.2⊆E) (hrd:Disjoint r.1 r.2)
 (hr'1:r'.1⊆E) (hr'2:r'.2⊆E)
 (himg:z1c π r s t) (hsep:z1b π r')
 (hc1:(r'.1∩r.2).Nonempty) (hc2:(r'.2∩r.1).Nonempty)
 (hint:r'.1\(r.1∪r.2)=∅∧r'.2\(r.1∪r.2)=∅)
 (hp:#r.1≤#r'.1) (hq:#r.2≤#r'.2) :
 r'.1=insert t (r.1.erase s)∧r'.2=insert s (r.2.erase t):=by
 have ⟨hP_int,hQ_int⟩:=z21 hr1 hr2 hr'1 hr'2 himg hsep hc1 (by rwa [inter_comm]:(r.1∩r'.2).Nonempty)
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
  have j:t∉r.1.erase s:=fun h=>disjoint_left.mp hrd (qme h) himg.2.1;rw[card_insert_of_notMem j,card_erase_of_mem himg.1]
  have:=card_pos.mpr ⟨s,himg.1⟩;omega
 have hcard2:#(insert s (r.2.erase t))=#r.2:=by
  have k:s∉r.2.erase t:=fun h=>disjoint_right.mp hrd (qme h) himg.1;rw[card_insert_of_notMem k,card_erase_of_mem himg.2.1]
  have:=card_pos.mpr ⟨t,himg.2.1⟩;omega
 exact ⟨eq_of_subset_of_card_le a (by omega),eq_of_subset_of_card_le e (by omega)⟩
lemma z37 {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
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
   · rw[if_neg (mt (hMV_eq r hr).mpr h22)];have h3:3≤#r.1∨3≤#r.2:=(hshape r hr).resolve_left h22;have f:=z33 (card_pos.mpr (hne r hr).1) (card_pos.mpr (hne r hr).2) h3
     have g:0≤ z6 r:=by dsimp[z6];positivity
     linarith [mul_le_mul_of_nonneg_right f g]
  calc _≤ ∑ r∈F,((5 / 16:ℚ)*z6 r+if r∈M∪V then (1 / 96:ℚ) else 0):=sum_le_sum d
    _ = (5 / 16:ℚ)* ∑ r∈F,z6 r+((#(M∪V):ℚ) / 96):=by
          rw[sum_add_distrib,← mul_sum,← sum_filter,
              Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hMV_sub]
          simp[div_eq_mul_inv]
    _ = _:=by rw[card_union_of_disjoint hMV_disj,Nat.cast_add]
 let uncov:Finset (E ≃ Fin #E):=Finset.univ.filter fun π=>¬∃ r∈F,z1b π r
 have hcost_ub: ∑ r∈F,z6 r+(uncov.card:ℚ) / (#E).factorial≤1:=by
  have j:(F:Set (SRow (ZMod N))).PairwiseDisjoint
   (fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>z1b π r):=by
   intro r1 hr1 r2 hr2 hne;refine disjoint_left.mpr fun π h1 h2=>?_;have k:=(mem_filter.mp h1).2;have l:=(mem_filter.mp h2).2;have ⟨hc1,hc2⟩:=hcross r1 hr1 r2 hr2 hne;rcases hc1 with ⟨x,hx⟩;rcases hc2 with ⟨y,hy⟩;have m:=mem_inter.mp hx;have n:=mem_inter.mp hy;exact lt_asymm (k x m.1 y n.2 ((hsub r1 hr1).1 m.1) ((hsub r1 hr1).2.1 n.2))
    (l y n.1 x m.2 ((hsub r2 hr2).1 n.1) ((hsub r2 hr2).2.1 m.2))
  have o:Disjoint (F.biUnion fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>z1b π r) uncov:=
   disjoint_left.mpr fun π h1 h2=>by
    rcases mem_biUnion.mp h1 with ⟨r,hr,hs⟩;exact (mem_filter.mp h2).2 ⟨r,hr,(mem_filter.mp hs).2⟩
  have q:=Finset.card_le_univ ((F.biUnion fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>z1b π r)∪uncov)
  have u:Fintype.card (E ≃ Fin #E)=(#E).factorial:=by
   rw[Fintype.card_congr (Equiv.equivCongr (Equiv.refl E) (Fintype.equivOfCardEq (by simp:Fintype.card (Fin #E)=Fintype.card E))),
    Fintype.card_perm,Fintype.card_coe]
  rw[card_union_of_disjoint o,card_biUnion j,u] at q;have v: ∑ r∈F,((Finset.univ.filter fun π:E ≃ Fin #E=>z1b π r).card:ℚ)=
   (#E).factorial* ∑ r∈F,z6 r:=by
   rw[mul_sum];exact sum_congr rfl fun r hr=>z20 E r (hsub r hr).1 (hsub r hr).2.1 (hsub r hr).2.2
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
   intro tr htr;have ⟨hall,r',hr'F,hne,h1,h2⟩:=mem_filter.mp htr;rcases mem_biUnion.mp hall with ⟨r,hrM,htr' ⟩;rcases mem_image.mp htr' with ⟨⟨s,t⟩,hp,hteq⟩;have hg:tr.1=r:=(congrArg Prod.fst hteq).symm;have hh:tr.2.1=s:=(congrArg (fun z=>z.2.1) hteq).symm;have hi:tr.2.2=t:=(congrArg (fun z=>z.2.2) hteq).symm;rw[hg,hh,hi] at h1 h2;have ⟨hs,ht⟩:=mem_product.mp hp;have hj:=hMV_sub (Finset.mem_union_left _ hrM);have hk:t∉r.1.erase s:=fun h=>disjoint_left.mp (hsub r hj).2.2 (qme h) ht;have hl:s∉r.2.erase t:=fun h=>disjoint_right.mp (hsub r hj).2.2 (qme h) hs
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
    intro tr1 h1 tr2 h2 heq;have haa:tr1.2.2=tr2.2.2:=congrArg Prod.fst heq;have hab:tr1.2.1=tr2.2.1:=congrArg Prod.snd heq;have hm1:=mem_filter.mp h1;have hm2:=mem_filter.mp h2;rcases mem_biUnion.mp (mem_filter.mp hm1.1).1 with ⟨r1,hr1M,htr1⟩;rcases mem_image.mp htr1 with ⟨⟨s1,t1⟩,hp1,hteq1⟩;rcases mem_biUnion.mp (mem_filter.mp hm2.1).1 with ⟨r2,hr2M,htr2⟩;rcases mem_image.mp htr2 with ⟨⟨s2,t2⟩,hp2,hteq2⟩;have hae:=hMV_sub (Finset.mem_union_left _ hr1M);have haf:=hMV_sub (Finset.mem_union_left _ hr2M);have hag:tr1.1=r1:=(congrArg Prod.fst hteq1).symm;have hah:tr1.2.1=s1:=(congrArg (fun z=>z.2.1) hteq1).symm;have hai:tr1.2.2=t1:=(congrArg (fun z=>z.2.2) hteq1).symm;have haj:tr2.1=r2:=(congrArg Prod.fst hteq2).symm;have hak:tr2.2.1=s2:=(congrArg (fun z=>z.2.1) hteq2).symm;have hal:tr2.2.2=t2:=(congrArg (fun z=>z.2.2) hteq2).symm;have ham:s1=s2:=hah.symm.trans (hab.trans hak);have han:t1=t2:=hai.symm.trans (haa.trans hal);have hns1:s1∉r1.1.erase s1:=Finset.notMem_erase _ _;have hnt1:t1∉r1.1.erase s1:=fun h=>disjoint_left.mp (hsub r1 hae).2.2 (qme h) (mem_product.mp hp1).2;have hnt2:t1∉r2.1.erase s1:=fun h=>disjoint_left.mp (hsub r2 haf).2.2 (qme h) (han ▸ (mem_product.mp hp2).2);have haq:s1∉r1.2.erase t1:=fun h=>disjoint_right.mp (hsub r1 hae).2.2 (qme h) (mem_product.mp hp1).1;have har:s1∉r2.2.erase t1:=fun h=>disjoint_right.mp (hsub r2 haf).2.2 (qme h) (ham ▸ (mem_product.mp hp2).1)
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
   rw[← card_image_of_injOn hz];refine z32 hN hA hinj (δ' - δ) P fun p hp=>?_;rcases mem_image.mp hp with ⟨tr,htr,rfl⟩;have hm:=mem_filter.mp htr;rcases mem_biUnion.mp (mem_filter.mp hm.1).1 with ⟨r,hrM,htr' ⟩;rcases mem_image.mp htr' with ⟨⟨s,t⟩,hp',hteq⟩;have hag:tr.1=r:=(congrArg Prod.fst hteq).symm;have hah:tr.2.1=s:=(congrArg (fun z=>z.2.1) hteq).symm;have hai:tr.2.2=t:=(congrArg (fun z=>z.2.2) hteq).symm;have hj:=hMV_sub (Finset.mem_union_left _ hrM);have ⟨hs,ht⟩:=mem_product.mp hp';have hk:t∉r.1.erase s:=fun h=>disjoint_left.mp (hsub r hj).2.2 (qme h) ht;have hl:s∉r.2.erase t:=fun h=>disjoint_right.mp (hsub r hj).2.2 (qme h) hs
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
  ((uncov.filter fun π=>z1c π tr.1 tr.2.1 tr.2.2).card:ℚ):=by
  intro tr htr;have ⟨hall,hnbad⟩:=mem_sdiff.mp htr;rcases mem_biUnion.mp hall with ⟨r,hrM,htr' ⟩;rcases mem_image.mp htr' with ⟨⟨s,t⟩,hp,hteq⟩;have hg:tr.1=r:=(congrArg Prod.fst hteq).symm;have hh:tr.2.1=s:=(congrArg (fun z=>z.2.1) hteq).symm;have hi:tr.2.2=t:=(congrArg (fun z=>z.2.2) hteq).symm;rw[hg,hh,hi];have hj:=hMV_sub (Finset.mem_union_left _ hrM);have ⟨hs,ht⟩:=mem_product.mp hp;have hB:∀ r' ∈F,r' ≠ r→ r'.1∩r.2={t}→ r'.2∩r.1={s}→
   let SP:=r'.1\(r.1∪r.2);let SQ:=r'.2\(r.1∪r.2)
   (SP∪SQ).Nonempty→
   z19 #r.1 #r.2 #SP #SQ+
    (if (fun _ => false) r' =true then
     (1 / 2:ℚ)*z19 #r.1 #r.2 #SP #SQ*
      ((#SP:ℚ)*(#SQ:ℚ) / (((#r.1+#SP:ℕ):ℚ)*((#r.2+#SQ:ℕ):ℚ)))
    else 0)≤3 / 5:=by
   intro r' _ _ _ _ SP SQ hne;simp only[Bool.false_eq_true,↓reduceIte,add_zero]
   have hpos:1≤#SP+#SQ:=by
    rcases hne with ⟨x,hx⟩;rcases mem_union.mp hx with h | h
    · have:=card_pos.mpr ⟨x,h⟩;omega
    · have:=card_pos.mpr ⟨x,h⟩;omega
   have hb:=z1a #r.1 #r.2 (#SP+#SQ) #SP #SQ rfl hpos;rw[(hM r hrM).1,(hM r hrM).2.1] at hb ⊢;norm_num at hb;exact hb
  have hay:=z34 E F hsub hcross r hj s t hs ht (fun _ => false) (3 / 5) (by norm_num) hB
  simp only[Bool.false_eq_true,Finset.filter_false,sum_empty,mul_zero,add_zero] at hay
  let imgSet:=Finset.univ.filter fun π:E ≃ Fin #E=>z1c π r s t
  have haz:imgSet.filter (fun π=>∃ r' ∈F,z1b π r')⊆
   imgSet.filter (fun π=>∃ r' ∈F.filter (fun r' =>r' ≠ r∧(r'.1\(r.1∪r.2)∪r'.2\(r.1∪r.2)).Nonempty),z1b π r'):=by
   intro π hπ;have ⟨hπi,r',hr'F,hsep' ⟩:=mem_filter.mp hπ;have hba:=(mem_filter.mp hπi).2
   have hne:r' ≠ r:=fun heq=>by
    subst heq;exact lt_asymm hba.2.2.2.2.1 (hsep' s hba.1 t hba.2.1 hba.2.2.1 hba.2.2.2.1)
   refine mem_filter.mpr ⟨hπi,r',mem_filter.mpr ⟨hr'F,hne,?_⟩,hsep' ⟩
   by_contra hemp
   rw[Finset.not_nonempty_iff_eq_empty,Finset.union_eq_empty] at hemp
   have hbc:#r'.1=2∧#r'.2=2:=by
    rcases hshape r' hr'F with h | h3 | h3
    · exact h
    · exfalso;have hbd:r'.1⊆r.1∪r.2:=sdiff_eq_empty_iff_subset.mp hemp.1;have ⟨hP_int,hQ_int⟩:=z21 (hsub r hj).1 (hsub r hj).2.1 (hsub r' hr'F).1 (hsub r' hr'F).2.1 hba hsep'
       (hcross r' hr'F r hj hne).1 (hcross r hj r' hr'F hne.symm).1
      have hbe:r'.1⊆insert t (r.1.erase s):=fun x hx=>by
       rcases mem_union.mp (hbd hx) with hx1 | hx2
       · by_cases hxs:x=s
         · exfalso;have hbf:s∈r'.2:=(mem_inter.mp (hQ_int ▸ Finset.mem_singleton_self s)).1;have hlt:=hsep' x hx s hbf ((hsub r' hr'F).1 hx) ((hsub r' hr'F).2.1 hbf);have he:(⟨x,(hsub r' hr'F).1 hx⟩:E)=⟨s,(hsub r' hr'F).2.1 hbf⟩:=Subtype.ext hxs;exact lt_irrefl _ (he ▸ hlt)
         · exact Finset.mem_insert_of_mem (mem_erase.mpr ⟨hxs,hx1⟩)
       · have:x∈r'.1∩r.2:=mem_inter.mpr ⟨hx,hx2⟩;rw[hP_int,mem_singleton] at this;exact this.symm ▸ Finset.mem_insert_self t _
      have hc:=card_le_card hbe;have hk:t∉r.1.erase s:=fun h=>disjoint_left.mp (hsub r hj).2.2 (qme h) ht;rw[card_insert_of_notMem hk,card_erase_of_mem hs,(hM r hrM).1] at hc;omega
    · exfalso;have hbd:r'.2⊆r.1∪r.2:=sdiff_eq_empty_iff_subset.mp hemp.2;have ⟨hP_int,hQ_int⟩:=z21 (hsub r hj).1 (hsub r hj).2.1 (hsub r' hr'F).1 (hsub r' hr'F).2.1 hba hsep'
       (hcross r' hr'F r hj hne).1 (hcross r hj r' hr'F hne.symm).1
      have hbe:r'.2⊆insert s (r.2.erase t):=fun y hy=>by
       rcases mem_union.mp (hbd hy) with hy1 | hy2
       · have:y∈r'.2∩r.1:=mem_inter.mpr ⟨hy,hy1⟩;rw[hQ_int,mem_singleton] at this;exact this.symm ▸ Finset.mem_insert_self s _
       · by_cases hyt:y=t
         · exfalso;have hbh:t∈r'.1:=(mem_inter.mp (hP_int ▸ Finset.mem_singleton_self t)).1;have hlt:=hsep' t hbh y hy ((hsub r' hr'F).1 hbh) ((hsub r' hr'F).2.1 hy);have he:(⟨t,(hsub r' hr'F).1 hbh⟩:E)=⟨y,(hsub r' hr'F).2.1 hy⟩:=Subtype.ext hyt.symm;exact lt_irrefl _ (he ▸ hlt)
         · exact Finset.mem_insert_of_mem (mem_erase.mpr ⟨hyt,hy2⟩)
      have hc:=card_le_card hbe;have hl:s∉r.2.erase t:=fun h=>disjoint_right.mp (hsub r hj).2.2 (qme h) hs;rw[card_insert_of_notMem hl,card_erase_of_mem ht,(hM r hrM).2.1] at hc;omega
   have hsw:=z36 (hsub r hj).1 (hsub r hj).2.1 (hsub r hj).2.2
    (hsub r' hr'F).1 (hsub r' hr'F).2.1 hba hsep' (hcross r' hr'F r hj hne).1
    (by have:=(hcross r' hr'F r hj hne).2;rwa [inter_comm] at this) hemp
    (by rw[(hM r hrM).1,hbc.1]) (by rw[(hM r hrM).2.1,hbc.2])
   exact hnbad (mem_filter.mpr ⟨hall,r',hr'F,hg ▸ hne,
    by rw[hg,hh,hi];exact hsw.1,by rw[hg,hh,hi];exact hsw.2⟩)
  have hsep_le:((imgSet.filter fun π=>∃ r' ∈F,z1b π r').card:ℚ)≤(3 / 5:ℚ)*(imgSet.card:ℚ):=
   le_trans (by exact_mod_cast card_le_card haz) hay
  have hbj:imgSet.filter (fun π=>∃ r' ∈F,z1b π r')∪uncov.filter (fun π=>z1c π r s t)=imgSet:=by
   ext π;simp only[imgSet,uncov,mem_union,mem_filter,mem_univ,true_and]
   exact ⟨fun h=>h.elim And.left And.right,fun h=>by by_cases hx:∃ r' ∈F,z1b π r';exact Or.inl ⟨h,hx⟩;exact Or.inr ⟨hx,h⟩⟩
  have hd_s:Disjoint (imgSet.filter fun π=>∃ r' ∈F,z1b π r') (uncov.filter fun π=>z1c π r s t):=
   disjoint_left.mpr fun π h1 h2=>(mem_filter.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).2
  have htot:((imgSet.filter fun π=>∃ r' ∈F,z1b π r').card:ℚ)+
   ((uncov.filter fun π=>z1c π r s t).card:ℚ)=(imgSet.card:ℚ):=by
   have h:=card_union_of_disjoint hd_s;rw[hbj] at h;exact_mod_cast h.symm
  have himg_c:(imgSet.card:ℚ)*24=(#E).factorial:=by
   have:=z2f E r (hsub r hj).1 (hsub r hj).2.1 (hsub r hj).2.2 hs ht
   have e:z6 r=1 / 6:=by dsimp[z6];rw[(hM r hrM).1,(hM r hrM).2.1];norm_num [Nat.choose]
   rw[(hM r hrM).1,(hM r hrM).2.1,e] at this;norm_num at this;linarith
  linarith
 have hbl: ∑ tr∈goodT,((uncov.filter fun π=>z1c π tr.1 tr.2.1 tr.2.2).card:ℚ)≤2*(uncov.card:ℚ):=by
  have hbm: ∑ tr∈goodT,((uncov.filter fun π=>z1c π tr.1 tr.2.1 tr.2.2).card:ℚ)=
   ∑ π∈uncov,((goodT.filter fun tr=>z1c π tr.1 tr.2.1 tr.2.2).card:ℚ):=by
   simp_rw[card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero];exact sum_comm
  rw[hbm]
  have q:∀ π∈uncov,(goodT.filter fun tr=>z1c π tr.1 tr.2.1 tr.2.2).card≤2:=fun π _ => by
   let Sπ:=(goodT.filter fun tr=>z1c π tr.1 tr.2.1 tr.2.2).image Prod.fst
   have hbn:Set.InjOn Prod.fst ((goodT.filter fun tr=>z1c π tr.1 tr.2.1 tr.2.2):Set (SRow (ZMod N)×ZMod N×ZMod N)):=by
    intro tr1 h1 tr2 h2 heq;have hi1:=(mem_filter.mp h1).2;have hi2:=(mem_filter.mp h2).2;rw[heq] at hi1;have ⟨hs,ht⟩:=z35 hi1 hi2;exact Prod.ext heq (Prod.ext hs ht)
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
   have heqS:Sπ.filter (fun r=>∃ s t,z1c π r s t)=Sπ:=Finset.filter_eq_self.mpr fun r hr=>by
    rcases mem_image.mp hr with ⟨tr,htr,rfl⟩;exact ⟨tr.2.1,tr.2.2,(mem_filter.mp htr).2⟩
   change #Sπ≤2;rw[← heqS];exact z29 hsubπ hcrπ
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
     _≤ ∑ tr∈goodT,((uncov.filter fun π=>z1c π tr.1 tr.2.1 tr.2.2).card:ℚ):=sum_le_sum haw
     _≤ _:=hbl
  have h4:(4*(#M:ℚ) - 2*(#V:ℚ))*((1 / 60:ℚ)*(#E).factorial)≤2*(uncov.card:ℚ):=
   le_trans (mul_le_mul_of_nonneg_right hbs (by positivity)) hbt
  field_simp[c.ne'];linarith
 linarith
lemma z38 {α:Type*} [DecidableEq α] {E C:Finset α}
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
lemma z39 {α:Type*} {r:SRow α} (h1:#r.1=2) (h2:#r.2=2) :
 z5 r=1 / 16:=by
 unfold z5;rw[h1,h2];norm_num
lemma z3a {α:Type*} {r:SRow α} (h1:#r.1=1) (h2:#r.2=1) :
 z5 r=1 / 4:=by
 unfold z5;rw[h1,h2];norm_num
lemma z3b {α:Type*} {r:SRow α} (h1:#r.1=2) (h2:#r.2=1) :
 z5 r=1 / 8:=by
 unfold z5;rw[h1,h2];norm_num
lemma z3c {α:Type*} {r:SRow α} (h1:#r.1=1) (h2:#r.2=2) :
 z5 r=1 / 8:=by
 unfold z5;rw[h1,h2];norm_num
lemma z3d {α:Type*} [DecidableEq α] {F:Finset (SRow α)}
 (hcross:z4 F) {r0:SRow α} (hr0:r0∈F) (he:r0.1=∅∨r0.2=∅) :
 F={r0}:=by
 ext r;constructor
 · intro hr;by_contra hne
   rw[mem_singleton] at hne;have ⟨hc1,hc2⟩:=hcross r0 hr0 r hr (Ne.symm hne);rcases he with h | h
   · rw[h,Finset.empty_inter] at hc1;exact Finset.not_nonempty_empty hc1
   · rw[h,Finset.inter_empty] at hc2;exact Finset.not_nonempty_empty hc2
 · intro hr;rw[mem_singleton.mp hr];exact hr0
lemma z3e {N:ℕ} (S C:Finset (ZMod N)) :
 ∑ x∈S\C,x+ ∑ x∈S∩C,x= ∑ x∈S,x:=by
 have hd:Disjoint (S\C) (S∩C):=disjoint_left.mpr fun _ h1 h2=>
  (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
 rw[← sum_union hd,Finset.sdiff_union_inter]
lemma z3f {α:Type*} {r:SRow α} {k:ℕ} (hk:k≤#r.1+#r.2) :
 z5 r≤1 / (2:ℚ)^k:=by
 unfold z5
 have a:(2:ℚ)^k≤(2:ℚ)^(#r.1+#r.2):=by
  exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk
 exact one_div_le_one_div_of_le (by positivity:(0:ℚ)<(2:ℚ)^k) a
lemma z40 {N:ℕ} {E:Finset (ZMod N)} {F:Finset (SRow (ZMod N))}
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
 have a:=z11 hsub hcross;refine ⟨a.1,a.2.1,?_,?_,a.2.2⟩
 · intro s hs;rcases mem_image.mp hs with ⟨r,hr,rfl⟩;dsimp[Prod.swap];linear_combination -hdisp r hr
 · intro s hs;rcases mem_image.mp hs with ⟨r,hr,rfl⟩;dsimp[Prod.swap];have:=hbal r hr;omega
lemma z41 {α:Type*} [DecidableEq α] {S:Finset α} {x:α} (h:#S=2) (hx:x∈S) :
 ∃ y,y≠ x∧S={x,y}:=by
 have hc:#(S.erase x)=1:=by rw[card_erase_of_mem hx,h]
 rcases card_eq_one.mp hc with ⟨y,hy⟩;have a:=mem_erase.mp (hy ▸ Finset.mem_singleton_self y);refine ⟨y,a.1,?_⟩;ext z;simp only[mem_insert,mem_singleton]
 exact ⟨fun hz=>by by_cases b:z=x;exact Or.inl b;exact Or.inr (mem_singleton.mp (hy ▸ mem_erase.mpr ⟨b,hz⟩)),
  fun hz=>hz.elim (· ▸ hx) (· ▸ a.2)⟩
section H3_SEC
variable [hprem_h3:Fact (∀{N:ℕ}(hN:0< N){A E:Finset (ZMod N)},E⊆A→ IsValidMod A→ Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠ s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→ let rm (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/(2:ℚ)^(#r.1+#r.2);let rc (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/(Nat.choose (#r.1+#r.2) #r.1:ℚ);(∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x- ∑ x∈r.2,x=d)→(∀ r∈F,#r.1=#r.2∧3≤#r.1)→ ∑ r∈F,rm r≤2555/9792)∧(∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x- ∑ x∈r.2,x=d)→(∀ r∈F,#r.1=#r.2∧2≤#r.1)→2≤#(F.filter fun r=>#r.1=2)→ ∑ r∈F,rm r≤1/4)∧(∀ M⊆F,(∀ r∈F,2≤#r.1∧3≤#r.2)→∀ d:ZMod N,(∀ r∈M,#r.1=2∧#r.2=3∧ ∑ x∈r.1,x- ∑ x∈r.2,x=d)→((∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3))∨∃ e:ZMod N,∀ r∈F,r∉M→#r.1=2→#r.2=3→ ∑ x∈r.1,x- ∑ x∈r.2,x=e)→(1+(if ∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3) then (1/9:ℚ) else 2/27))* ∑ r∈M,rc r+ ∑ r∈F\M,rc r≤1))]
lemma z42 {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z4 F)
 {d:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=d)
 (hbal:∀ r∈F,#r.1=#r.2∧3≤#r.1): ∑ r∈F,z5 r≤2555 / 9792:=
 (hprem_h3.out hN hEA hA hinj hsub hcross).1 d hdisp hbal
lemma z43 {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z4 F)
 {d:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=d)
 (hbal:∀ r∈F,#r.1=#r.2∧2≤#r.1) (hm2:2≤#(F.filter fun r=>#r.1=2)) :
 ∑ r∈F,z5 r≤1 / 4:=
 (hprem_h3.out hN hEA hA hinj hsub hcross).2.1 d hdisp hbal hm2
lemma z44 {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F M:Finset (SRow (ZMod N))} (hMF:M⊆F)
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z4 F)
 (hsz:∀ r∈F,2≤#r.1∧3≤#r.2) {d:ZMod N}
 (hM:∀ r∈M,#r.1=2∧#r.2=3∧ ∑ x∈r.1,x - ∑ x∈r.2,x=d)
 (hoth:(∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3))∨
  ∃ e:ZMod N,∀ r∈F,r∉M→#r.1=2→#r.2=3→ ∑ x∈r.1,x - ∑ x∈r.2,x=e) :
 (1+(if ∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3) then (1 / 9:ℚ) else 2 / 27))*
  ∑ r∈M,z6 r+ ∑ r∈F\M,z6 r≤1:=
 (hprem_h3.out hN hEA hA hinj hsub hcross).2.2 M hMF hsz d hM hoth
lemma perm_cost_le_one {α:Type*} [DecidableEq α] {E:Finset α} {F:Finset (SRow α)}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F) :
 ∑ r∈F,z6 r≤1:=by
 have a:(0:ℚ)<(#E).factorial:=by exact_mod_cast Nat.factorial_pos #E
 have b:(F:Set (SRow α)).PairwiseDisjoint
  (fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>z1b π r):=by
  intro r1 hr1 r2 hr2 hne;refine disjoint_left.mpr fun π h1 h2=>?_;have c:=(mem_filter.mp h1).2;have d:=(mem_filter.mp h2).2;have ⟨hc1,hc2⟩:=hcross r1 hr1 r2 hr2 hne;rcases hc1 with ⟨x,hx⟩;rcases hc2 with ⟨y,hy⟩;have e:=mem_inter.mp hx;have f:=mem_inter.mp hy;exact lt_asymm (c x e.1 y f.2 ((hsub r1 hr1).1 e.1) ((hsub r1 hr1).2.1 f.2))
   (d y f.1 x e.2 ((hsub r2 hr2).1 f.1) ((hsub r2 hr2).2.1 e.2))
 have g:=Finset.card_le_univ (F.biUnion fun r=>Finset.univ.filter fun π:E ≃ Fin #E=>z1b π r)
 have h:Fintype.card (E ≃ Fin #E)=(#E).factorial:=by
  rw[Fintype.card_congr (Equiv.equivCongr (Equiv.refl E) (Fintype.equivOfCardEq (by simp:Fintype.card (Fin #E)=Fintype.card E))),
   Fintype.card_perm,Fintype.card_coe]
 rw[card_biUnion b,h] at g;have j: ∑ r∈F,((Finset.univ.filter fun π:E ≃ Fin #E=>z1b π r).card:ℚ)=
  (#E).factorial* ∑ r∈F,z6 r:=by
  rw[mul_sum];exact sum_congr rfl fun r hr=>z20 E r (hsub r hr).1 (hsub r hr).2.1 (hsub r hr).2.2
 have k:(#E).factorial* ∑ r∈F,z6 r≤(#E).factorial*1:=by
  rw[mul_one,← j];exact_mod_cast g
 exact le_of_mul_le_mul_left k a
lemma z45 {α:Type*} [DecidableEq α] {G:Finset (SRow α)}
 (hcross:z4 G) {r1:SRow α} (hr1:r1∈G) {y:α} (hq1:r1.2={y})
 {s:SRow α} (hs:s∈G) (hne:s≠ r1):y∈s.1:=by
 rcases (hcross s hs r1 hr1 hne).1 with ⟨z,hz⟩;have ⟨hz1,hz2⟩:=mem_inter.mp hz;rw[hq1,mem_singleton] at hz2;exact hz2 ▸ hz1
lemma z46 {α:Type*} [DecidableEq α] {G B:Finset (SRow α)}
 (hsub:∀ r∈G,r.1⊆r.1∪r.2∧r.2⊆r.1∪r.2∧Disjoint r.1 r.2)
 (hcross:z4 G) (hBG:B⊆G)
 (hB21:∀ r∈B,#r.1=2∧#r.2=1) :
 (∀ r1∈B,∀ r2∈B,r1≠ r2→ r1.2≠ r2.2)∧
 (∀ r1∈B,∀ r2∈B,r1≠ r2→ r2.2⊆r1.1)∧
 #B≤3:=by
 have c:∀ r1∈B,∀ r2∈B,r1≠ r2→ r2.2⊆r1.1:=fun r1 h1 r2 h2 hne=>by
  rcases card_eq_one.mp (hB21 r2 h2).2 with ⟨y,hy⟩;rw[hy,singleton_subset_iff];exact z45 hcross (hBG h2) hy (hBG h1) hne
 have d:∀ r1∈B,∀ r2∈B,r1≠ r2→ r1.2≠ r2.2:=fun r1 h1 r2 h2 hne heq=>by
  rcases card_eq_one.mp (hB21 r1 h1).2 with ⟨y,hy⟩;have e:y∈r1.1:=c r1 h1 r2 h2 hne (heq ▸ hy ▸ Finset.mem_singleton_self y);have f:y∈r1.2:=hy ▸ Finset.mem_singleton_self y;exact disjoint_left.mp (hsub r1 (hBG h1)).2.2 e f
 have g:#B≤3:=by
  by_contra hgt;have h4:4≤#B:=by omega
  rcases Finset.exists_subset_card_eq h4 with ⟨S,hSB,hSc⟩
  rcases card_pos.mp (by omega:0<#S) with ⟨r0,hr0S⟩;have j:=hSB hr0S
  let T:=(S.erase r0).biUnion Prod.snd
  have k:T⊆r0.1:=fun z hz=>by
   rcases mem_biUnion.mp hz with ⟨r,hr,hzr⟩;have l:=mem_erase.mp hr;exact c r0 j r (hSB l.2) l.1.symm hzr
  have m:#T=3:=by
   have hd:((S.erase r0:Finset (SRow α)):Set (SRow α)).PairwiseDisjoint Prod.snd:=
    fun a ha b hb hne=>by
     rcases card_eq_one.mp (hB21 a (hSB (qme ha))).2 with ⟨ya,hya⟩;rcases card_eq_one.mp (hB21 b (hSB (qme hb))).2 with ⟨yb,hyb⟩;dsimp only[Function.onFun];rw[hya,hyb,Finset.disjoint_singleton];exact fun h=>d a (hSB (qme ha)) b (hSB (qme hb)) hne
      (hya.trans ((congrArg singleton h).trans hyb.symm))
   rw[card_biUnion hd]
   have: ∑ r∈S.erase r0,#r.2= ∑ _r∈S.erase r0,1:=
    sum_congr rfl fun r hr=>(hB21 r (hSB (qme hr))).2
   rw[this,sum_const,smul_eq_mul,mul_one,card_erase_of_mem hr0S,hSc]
  have:=card_le_card k
  rw[m,(hB21 r0 j).1] at this;omega
 exact ⟨d,c,g⟩
lemma z47 {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {r1 r2 r3:SRow (ZMod N)}
 (hsub:∀ r∈({r1,r2,r3}:Finset (SRow (ZMod N))),r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 ({r1,r2,r3}:Finset (SRow (ZMod N))))
 (h21:∀ r∈({r1,r2,r3}:Finset (SRow (ZMod N))),#r.1=2∧#r.2=1)
 (h12:r1≠ r2) (h13:r1≠ r3) (h23:r2≠ r3) :
 (∑ x∈r1.1,x - ∑ x∈r1.2,x)≠(∑ x∈r2.1,x - ∑ x∈r2.2,x):=by
 intro m
 have a:r1∈({r1,r2,r3}:Finset (SRow (ZMod N))):=by simp
 have b:r2∈({r1,r2,r3}:Finset (SRow (ZMod N))):=by simp
 have c:r3∈({r1,r2,r3}:Finset (SRow (ZMod N))):=by simp
 have d:=z46 (fun r hr=>⟨subset_union_left,subset_union_right,(hsub r hr).2.2⟩)
  hcross (Finset.Subset.refl _) h21
 rcases card_eq_one.mp (h21 r1 a).2 with ⟨z1,hz1⟩;rcases card_eq_one.mp (h21 r2 b).2 with ⟨z2,hz2⟩;rcases card_eq_one.mp (h21 r3 c).2 with ⟨z3,hz3⟩;have e:z1≠ z2:=fun h=>d.1 r1 a r2 b h12 (hz1.trans (h ▸ hz2.symm));have f:z1≠ z3:=fun h=>d.1 r1 a r3 c h13 (hz1.trans (h ▸ hz3.symm));have g:z2≠ z3:=fun h=>d.1 r2 b r3 c h23 (hz2.trans (h ▸ hz3.symm));have j:r1.1={z2,z3}:=(eq_of_subset_of_card_le
  (fun z hz=>by
   simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl
   · exact d.2.1 r1 a r2 b h12 (hz2 ▸ Finset.mem_singleton_self _)
   · exact d.2.1 r1 a r3 c h13 (hz3 ▸ Finset.mem_singleton_self _))
  (by rw[(h21 r1 a).1,Finset.card_pair g])).symm
 have k:r2.1={z1,z3}:=(eq_of_subset_of_card_le
  (fun z hz=>by
   simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl
   · exact d.2.1 r2 b r1 a h12.symm (hz1 ▸ Finset.mem_singleton_self _)
   · exact d.2.1 r2 b r3 c h23 (hz3 ▸ Finset.mem_singleton_self _))
  (by rw[(h21 r2 b).1,Finset.card_pair f])).symm
 rw[j,hz1,k,hz2,sum_pair g,sum_pair f,
  sum_singleton,sum_singleton] at m
 have l:2*z1=2*z2:=by linear_combination -m
 exact e (hinj (hEA ((hsub r1 a).2.1 (hz1 ▸ Finset.mem_singleton_self z1)))
  (hEA ((hsub r2 b).2.1 (hz2 ▸ Finset.mem_singleton_self z2))) l)
lemma z48 {α:Type*} [DecidableEq α] {E':Finset α} {G:Finset (SRow α)}
 (hsub:∀ r∈G,r.1⊆E' ∧r.2⊆E' ∧Disjoint r.1 r.2)
 (hcross:z4 G)
 (_hsz:∀ r∈G,r.1.Nonempty∧r.2.Nonempty∧3≤#r.1+#r.2)
 {r1:SRow α} (hr1:r1∈G) (h21:#r1.1=2∧#r1.2=1)
 (hother_sz4:∀ r∈G.erase r1,4≤#r.1+#r.2) :
 ∑ r∈G,z5 r≤5 / 16:=by
 rcases card_eq_one.mp h21.2 with ⟨y,hy⟩
 let G':=G.erase r1
 have c:∀ r∈G',y∈r.1:=fun r hr=>
  z45 hcross hr1 hy (qme hr) (mem_erase.mp hr).1
 have d:∀ r∈G',Disjoint r.2 {y}:=fun r hr=>
  Finset.disjoint_singleton_right.mpr (disjoint_left.mp (hsub r (qme hr)).2.2 (c r hr))
 have e:=z10 (E:=E') (S:={y}) (R:=G')
  (fun r hr=>hsub r (qme hr))
  (fun a ha b hb hne=>hcross a (qme ha) b (qme hb) hne)
  d
 have f: ∑ r∈G',z5 r=(1 / 2:ℚ)* ∑ t∈G'.image (fun r=>(r.1\{y},r.2)),z5 t:=by
  rw[mul_sum,sum_image e.1];refine sum_congr rfl fun r hr=>?_;unfold z5;dsimp only
  have hc:#(r.1\{y})+1=#r.1:=by
   have:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (c r hr))
   rw[card_singleton] at this;omega
  rw[show #r.1+#r.2=(#(r.1\{y})+#r.2)+1 by omega,pow_succ];ring
 have hG'_le: ∑ t∈G'.image (fun r=>(r.1\{y},r.2)),z5 t≤3 / 8:=by
  by_cases g:∃ t0∈G'.image (fun r=>(r.1\{y},r.2)),t0.1=∅∨t0.2=∅
  · rcases g with ⟨t0,ht0,he⟩
    rw[z3d e.2.2 ht0 he,sum_singleton];rcases mem_image.mp ht0 with ⟨r,hr,rfl⟩;have h4:=hother_sz4 r hr
    have hc:#(r.1\{y})+1=#r.1:=by
     have:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (c r hr))
     rw[card_singleton] at this;omega
    exact (z3f (k:=3) (by dsimp only;omega)).trans (by norm_num)
  · push Not at g
    exact z2c e.2.1 (fun t ht=>by
     rcases mem_image.mp ht with ⟨r,hr,rfl⟩;have h4:=hother_sz4 r hr
     have hc:#(r.1\{y})+1=#r.1:=by
      have:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (c r hr))
      rw[card_singleton] at this;omega
     exact ⟨(g _ ht).1,(g _ ht).2,by dsimp only;omega⟩) e.2.2
 rw[← Finset.add_sum_erase G z5 hr1,z3b h21.1 h21.2,f];linarith
lemma z49 {α:Type*} [DecidableEq α] {E':Finset α} {G:Finset (SRow α)}
 (hsub:∀ r∈G,r.1⊆E' ∧r.2⊆E' ∧Disjoint r.1 r.2)
 (hcross:z4 G)
 {r1 r2:SRow α} (hr1:r1∈G) (hr2:r2∈G) (hne:r1≠ r2)
 (h1:#r1.1=2∧#r1.2=1) (h2:#r2.1=2∧#r2.2=1)
 (hother_sz4:∀ r∈G\{r1,r2},4≤#r.1+#r.2)
 (hno_opp:∀ a∈G\{r1,r2},∀ b∈G\{r1,r2},
  #a.1=3→#a.2=1→#b.1=3→#b.2=1→
  ∀ y1 y2:α,r1.2={y1}→ r2.2={y2}→
  a.1\{y1,y2}=b.2→ a.2=b.1\{y1,y2}→ False) :
 ∑ r∈G,z5 r≤11 / 32∧#(G.filter fun r=>#r.1=2∧#r.2=2)≤1:=by
 rcases card_eq_one.mp h1.2 with ⟨y1,hy1⟩;rcases card_eq_one.mp h2.2 with ⟨y2,hy2⟩;have c:=z46 (fun r hr=>⟨subset_union_left,subset_union_right,(hsub r hr).2.2⟩)
  hcross (show ({r1,r2}:Finset (SRow α))⊆G by intro r hr;simp at hr;rcases hr with rfl | rfl <;> assumption)
  (fun r hr=>by simp at hr;rcases hr with rfl | rfl <;> assumption)
 have d:y1≠ y2:=fun h=>c.1 r1 (by simp) r2 (by simp) hne (hy1.trans (h ▸ hy2.symm))
 let G':=G\{r1,r2}
 have e:∀ r∈G',({y1,y2}:Finset α)⊆r.1:=fun r hr=>by
  have g:=(mem_sdiff.mp hr).1
  have j:r≠ r1∧r≠ r2:=by simpa using (mem_sdiff.mp hr).2
  intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl
  · exact z45 hcross hr1 hy1 g j.1
  · exact z45 hcross hr2 hy2 g j.2
 have l:∀ r∈G',Disjoint r.2 ({y1,y2}:Finset α):=fun r hr=>
  disjoint_right.mpr fun z hz=>disjoint_left.mp (hsub r (mem_sdiff.mp hr).1).2.2 (e r hr hz)
 have m:=z10 (E:=E') (S:=({y1,y2}:Finset α)) (R:=G')
  (fun r hr=>hsub r (mem_sdiff.mp hr).1)
  (fun a ha b hb hne' =>hcross a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hne')
  l
 have n:#(G.filter fun r=>#r.1=2∧#r.2=2)≤1:=by
  by_contra hgt;have o:2≤#(G.filter fun r=>#r.1=2∧#r.2=2):=by omega
  rcases Finset.exists_subset_card_eq o with ⟨T,hTF,hTc⟩;rcases card_eq_two.mp hTc with ⟨a,b,hab,hTeq⟩
  have p:=hTF (by rw[hTeq];exact Finset.mem_insert_self a _)
  have q:=hTF (by rw[hTeq];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have s:=(mem_filter.mp p).1;have u:=(mem_filter.mp q).1;have v:=(mem_filter.mp p).2;have w:=(mem_filter.mp q).2
  have x:a∈G':=mem_sdiff.mpr ⟨s,by simp;exact ⟨fun h=>by subst h;omega,fun h=>by subst h;omega⟩⟩
  have y:b∈G':=mem_sdiff.mpr ⟨u,by simp;exact ⟨fun h=>by subst h;omega,fun h=>by subst h;omega⟩⟩
  have hpa:a.1={y1,y2}:=(eq_of_subset_of_card_le (e a x) (by rw[v.1,Finset.card_pair d])).symm
  have hpb:b.1={y1,y2}:=(eq_of_subset_of_card_le (e b y) (by rw[w.1,Finset.card_pair d])).symm
  rcases (hcross a s b u hab).1 with ⟨z,hz⟩;have ⟨hz1,hz2⟩:=mem_inter.mp hz;exact disjoint_left.mp (hsub b u).2.2 (hpb ▸ hpa ▸ hz1) hz2
 have hg: ∑ r∈G',z5 r=(1 / 4:ℚ)* ∑ t∈G'.image (fun r=>(r.1\{y1,y2},r.2)),z5 t:=by
  rw[mul_sum,sum_image m.1];refine sum_congr rfl fun r hr=>?_;unfold z5;dsimp only
  have hc:#(r.1\{y1,y2})+2=#r.1:=by
   have:=card_sdiff_add_card_eq_card (e r hr)
   rw[Finset.card_pair d] at this;omega
  rw[show #r.1+#r.2=(#(r.1\{y1,y2})+#r.2)+2 by omega,pow_add];norm_num
 have hG'_le: ∑ t∈G'.image (fun r=>(r.1\{y1,y2},r.2)),z5 t≤3 / 8:=by
  by_cases hj:∃ t0∈G'.image (fun r=>(r.1\{y1,y2},r.2)),t0.1=∅∨t0.2=∅
  · rcases hj with ⟨t0,ht0,he⟩
    rw[z3d m.2.2 ht0 he,sum_singleton];rcases mem_image.mp ht0 with ⟨r,hr,rfl⟩;have h4:=hother_sz4 r hr
    have hc:#(r.1\{y1,y2})+2=#r.1:=by
     have:=card_sdiff_add_card_eq_card (e r hr)
     rw[Finset.card_pair d] at this;omega
    exact (z3f (k:=2) (by dsimp only;omega)).trans (by norm_num)
  · push Not at hj
    refine z2d m.2.1 (fun t ht=>⟨(hj t ht).1,(hj t ht).2⟩) m.2.2 ?_;intro t1 ht1 t2 ht2 p1 q1 p2 q2 e1 e2;rcases mem_image.mp ht1 with ⟨a,ha,rfl⟩;rcases mem_image.mp ht2 with ⟨b,hb,rfl⟩
    have hca:#(a.1\{y1,y2})+2=#a.1:=by
     have:=card_sdiff_add_card_eq_card (e a ha);rw[Finset.card_pair d] at this;omega
    have hcb:#(b.1\{y1,y2})+2=#b.1:=by
     have:=card_sdiff_add_card_eq_card (e b hb);rw[Finset.card_pair d] at this;omega
    dsimp only at p1 q1 p2 q2 e1 e2
    exact hno_opp a ha b hb (by omega) q1 (by omega) q2 y1 y2 hy1 hy2 e1 e2
 have hh:({r1,r2}:Finset (SRow α))⊆G:=fun r hr=>by simp at hr;rcases hr with rfl | rfl <;> assumption
 have hi: ∑ r∈G,z5 r=z5 r1+z5 r2+ ∑ r∈G',z5 r:=by
  have:=(Finset.sum_sdiff hh (f:=z5)).symm
  rw[sum_pair hne] at this;linarith
 exact ⟨by rw[hi,z3b h1.1 h1.2,z3b h2.1 h2.2,hg];linarith,n⟩
lemma z4a {α:Type*} [DecidableEq α] {E':Finset α} {G:Finset (SRow α)}
 (hsub:∀ r∈G,r.1⊆E' ∧r.2⊆E' ∧Disjoint r.1 r.2)
 (hcross:z4 G)
 {rC:SRow α} (hrC:rC∈G) (h11:#rC.1=1∧#rC.2=1)
 (hother_sz3:∀ r∈G.erase rC,3≤#r.1+#r.2)
 (hno_opp:∀ a∈G.erase rC,∀ b∈G.erase rC,
  #a.1=2→#a.2=2→#b.1=2→#b.2=2→
  ∀ p q:α,rC.1={p}→ rC.2={q}→
  a.1.erase q=b.2.erase p→ a.2.erase p=b.1.erase q→ False) :
 ∑ r∈G,z5 r≤3 / 8∧
 ((∀ r∈G.erase rC,4≤#r.1+#r.2)→ ∑ r∈G,z5 r≤11 / 32)∧
 ((∃ rB∈G.erase rC,#rB.1+#rB.2=3)→∀ r∈G.erase rC,#r.1+#r.2=3∧∀ r' ∈G.erase rC,r' =r):=by
 rcases card_eq_one.mp h11.1 with ⟨p,hp⟩;rcases card_eq_one.mp h11.2 with ⟨q,hq⟩
 let G':=G.erase rC
 have c:∀ r∈G',q∈r.1:=fun r hr=>by
  rcases (hcross r (qme hr) rC hrC (mem_erase.mp hr).1).1 with ⟨z,hz⟩;have ⟨hz1,hz2⟩:=mem_inter.mp hz;rw[hq,mem_singleton] at hz2;exact hz2 ▸ hz1
 have d:∀ r∈G',p∈r.2:=fun r hr=>by
  rcases (hcross r (qme hr) rC hrC (mem_erase.mp hr).1).2 with ⟨z,hz⟩;have ⟨hz1,hz2⟩:=mem_inter.mp hz;rw[hp,mem_singleton] at hz1;exact hz1 ▸ hz2
 have e:Set.InjOn (fun r:SRow α=>(r.1.erase q,r.2.erase p)) (G':Set (SRow α)):=by
  intro a ha b hb heq;exact Prod.ext
   (by rw[← insert_erase (c a ha),← insert_erase (c b hb),show a.1.erase q=b.1.erase q from congrArg Prod.fst heq])
   (by rw[← insert_erase (d a ha),← insert_erase (d b hb),show a.2.erase p=b.2.erase p from congrArg Prod.snd heq])
 let H:=G'.image fun r=>(r.1.erase q,r.2.erase p)
 have f:∀ t∈H,t.1⊆E' \{p,q}∧t.2⊆E' \{p,q}∧Disjoint t.1 t.2:=by
  intro t ht;rcases mem_image.mp ht with ⟨r,hr,rfl⟩;have g:=qme hr
  refine ⟨fun z hz=>mem_sdiff.mpr ⟨(hsub r g).1 (qme hz),by
   simp only[mem_insert,mem_singleton,not_or];exact ⟨fun h=>disjoint_left.mp (hsub r g).2.2 (qme hz) (h ▸ d r hr),(mem_erase.mp hz).1⟩⟩,
   fun z hz=>mem_sdiff.mpr ⟨(hsub r g).2.1 (qme hz),by
    simp only[mem_insert,mem_singleton,not_or];exact ⟨(mem_erase.mp hz).1,fun h=>disjoint_right.mp (hsub r g).2.2 (qme hz) (h ▸ c r hr)⟩⟩,
   Disjoint.mono (erase_subset _ _) (erase_subset _ _) (hsub r g).2.2⟩
 have j:z4 H:=by
  intro t1 ht1 t2 ht2 hnet;rcases mem_image.mp ht1 with ⟨a,ha,rfl⟩;rcases mem_image.mp ht2 with ⟨b,hb,rfl⟩
  have l:a≠ b:=fun h=>hnet (by subst h;rfl)
  have ⟨n,o⟩:=hcross a (qme ha) b (qme hb) l
  constructor
  · rcases n with ⟨z,hz⟩;have ⟨hz1,hz2⟩:=mem_inter.mp hz
    exact ⟨z,mem_inter.mpr ⟨mem_erase.mpr ⟨fun h=>disjoint_right.mp (hsub b (qme hb)).2.2 hz2 (h ▸ c b hb),hz1⟩,
     mem_erase.mpr ⟨fun h=>disjoint_left.mp (hsub a (qme ha)).2.2 hz1 (h ▸ d a ha),hz2⟩⟩⟩
  · rcases o with ⟨z,hz⟩;have ⟨hz2,hz1⟩:=mem_inter.mp hz
    exact ⟨z,mem_inter.mpr ⟨mem_erase.mpr ⟨fun h=>disjoint_right.mp (hsub a (qme ha)).2.2 hz1 (h ▸ c a ha),hz2⟩,
     mem_erase.mpr ⟨fun h=>disjoint_left.mp (hsub b (qme hb)).2.2 hz2 (h ▸ d b hb),hz1⟩⟩⟩
 have m: ∑ r∈G',z5 r=(1 / 4:ℚ)* ∑ t∈H,z5 t:=by
  rw[mul_sum,sum_image e];refine sum_congr rfl fun r hr=>?_;unfold z5;dsimp only;rw[card_erase_of_mem (c r hr),card_erase_of_mem (d r hr)];have n:=card_pos.mpr ⟨q,c r hr⟩;have o:=card_pos.mpr ⟨p,d r hr⟩
  rw[show #r.1+#r.2=(#r.1 - 1+(#r.2 - 1))+2 by omega,pow_add];norm_num
 have s:∀ rB∈G',#rB.1+#rB.2=3→ G' ={rB}:=fun rB hrB h3=>by
  have n:=card_pos.mpr ⟨q,c rB hrB⟩;have o:=card_pos.mpr ⟨p,d rB hrB⟩
  have he:rB.1.erase q=∅∨rB.2.erase p=∅:=by
   rw[← card_eq_zero,← card_eq_zero,card_erase_of_mem (c rB hrB),card_erase_of_mem (d rB hrB)];omega
  have u:=z3d j (Finset.mem_image_of_mem _ hrB) he;ext r;constructor
  · intro hr;have hm:(r.1.erase q,r.2.erase p)∈H:=Finset.mem_image_of_mem (fun x:SRow α=>(x.1.erase q,x.2.erase p)) hr;rw[u,mem_singleton] at hm;exact mem_singleton.mpr (e hr hrB hm)
  · intro hr;rw[mem_singleton.mp hr];exact hrB
 have htot_eq: ∑ r∈G,z5 r=1 / 4+(1 / 4:ℚ)* ∑ t∈H,z5 t:=by
  rw[← Finset.add_sum_erase G z5 hrC,z3a h11.1 h11.2,m]
 have v:(∀ r∈G',4≤#r.1+#r.2)→ ∑ t∈H,z5 t≤3 / 8:=fun h4=>by
  by_cases hc:∃ t0∈H,t0.1=∅∨t0.2=∅
  · rcases hc with ⟨t0,ht0,he⟩
    rw[z3d j ht0 he,sum_singleton];rcases mem_image.mp ht0 with ⟨r,hr,rfl⟩;have h4r:=h4 r hr;have n:=card_pos.mpr ⟨q,c r hr⟩;have o:=card_pos.mpr ⟨p,d r hr⟩
    exact (z3f (k:=2) (by dsimp only;rw[card_erase_of_mem (c r hr),card_erase_of_mem (d r hr)];omega)).trans (by norm_num)
  · push Not at hc
    refine z2d f (fun t ht=>⟨(hc t ht).1,(hc t ht).2⟩) j ?_;intro t1 ht1 t2 ht2 p1 q1 p2 q2 e1 e2;rcases mem_image.mp ht1 with ⟨a,ha,rfl⟩;rcases mem_image.mp ht2 with ⟨b,hb,rfl⟩;dsimp only at p1 q1 p2 q2 e1 e2;rw[card_erase_of_mem (c a ha)] at p1;rw[card_erase_of_mem (d a ha)] at q1;rw[card_erase_of_mem (c b hb)] at p2;rw[card_erase_of_mem (d b hb)] at q2
    have:=card_pos.mpr ⟨q,c a ha⟩;have:=card_pos.mpr ⟨p,d a ha⟩
    have:=card_pos.mpr ⟨q,c b hb⟩;have:=card_pos.mpr ⟨p,d b hb⟩
    exact hno_opp a ha b hb (by omega) (by omega) (by omega) (by omega) p q hp hq e1 e2
 refine ⟨?_,fun h4=>by linarith [v h4],fun ⟨rB,hrB,h3⟩ r hr=>?_⟩
 · by_cases h3:∃ rB∈G',#rB.1+#rB.2=3
   · rcases h3 with ⟨rB,hrB,h3B⟩;have w:=s rB hrB h3B;rw[← Finset.add_sum_erase G z5 hrC,z3a h11.1 h11.2,show G.erase rC=G' from rfl,w,sum_singleton]
     linarith [z3f (r:=rB) (k:=3) (by omega)]
   · push Not at h3
     have h4:∀ r∈G',4≤#r.1+#r.2:=fun r hr=>by have:=hother_sz3 r hr;have:=h3 r hr;omega
     linarith [v h4]
 · have w:=s rB hrB h3;have y:r=rB:=mem_singleton.mp (w ▸ hr);exact ⟨y ▸ h3,fun r' hr' =>(mem_singleton.mp (w ▸ hr')).trans y.symm⟩
lemma z4b {a1 a2 a3 a4 t0 t1 t2 t3 t4 u12 u23 u34 u41:ℕ}
 {w0 w1 w2 w3 w4 w12 w23 w34 w41:ℚ} {eps:Prop}
 (ha_le:a1≤3∧a2≤3∧a3≤3∧a4≤3)
 (ha_sum:a1+a2+a3+a4≤6)
 (hu_le:u12≤3∧u23≤3∧u34≤3∧u41≤3)
 (hB_cnt:u12+u23+u34+u41=t0+t1+t2+t3+t4)
 (hw1:w1+((a1:ℚ)+t1) / 2≤5 / 2+if a1=3 then 1 / 2 else 0)
 (hw2:w2+((a2:ℚ)+t2) / 2≤5 / 2+if a2=3 then 1 / 2 else 0)
 (hw3:w3+((a3:ℚ)+t3) / 2≤5 / 2+if a3=3 then 1 / 2 else 0)
 (hw4:w4+((a4:ℚ)+t4) / 2≤5 / 2+if a4=3 then 1 / 2 else 0)
 (hw0:w0+(t0:ℚ) / 2≤2+if eps then 1 / 2 else 0)
 (heps_a:eps→ t0=1∧a1=0∧a2=0∧a3=0∧a4=0)
 (ht0_1:t1=0→ a1=0→ w1≤1) (ht0_2:t2=0→ a2=0→ w2≤1)
 (ht0_3:t3=0→ a3=0→ w3≤1) (ht0_4:t4=0→ a4=0→ w4≤1)
 (ht2_1:t1=2→ a1=0→ w1+(t1:ℚ) / 2≤2) (ht2_2:t2=2→ a2=0→ w2+(t2:ℚ) / 2≤2)
 (ht2_3:t3=2→ a3=0→ w3+(t3:ℚ) / 2≤2) (ht2_4:t4=2→ a4=0→ w4+(t4:ℚ) / 2≤2)
 (hw12:w12≤(min a1 a2:ℚ) / 2+(u12:ℚ) / 2+if u12=3 then 1 / 2 else 0)
 (hw23:w23≤(min a2 a3:ℚ) / 2+(u23:ℚ) / 2+if u23=3 then 1 / 2 else 0)
 (hw34:w34≤(min a3 a4:ℚ) / 2+(u34:ℚ) / 2+if u34=3 then 1 / 2 else 0)
 (hw41:w41≤(min a4 a1:ℚ) / 2+(u41:ℚ) / 2+if u41=3 then 1 / 2 else 0)
 (hu1_12:u12=1→ a1=0→ a2=0→ w12≤0) (hu1_23:u23=1→ a2=0→ a3=0→ w23≤0)
 (hu1_34:u34=1→ a3=0→ a4=0→ w34≤0) (hu1_41:u41=1→ a4=0→ a1=0→ w41≤0)
 (hu3_12:u12=3→ a1=0∧a2=0∧w1+(t1:ℚ) / 2≤1 / 2∧w2+(t2:ℚ) / 2≤1 / 2)
 (hu3_23:u23=3→ a2=0∧a3=0∧w2+(t2:ℚ) / 2≤1 / 2∧w3+(t3:ℚ) / 2≤1 / 2)
 (hu3_34:u34=3→ a3=0∧a4=0∧w3+(t3:ℚ) / 2≤1 / 2∧w4+(t4:ℚ) / 2≤1 / 2)
 (hu3_41:u41=3→ a4=0∧a1=0∧w4+(t4:ℚ) / 2≤1 / 2∧w1+(t1:ℚ) / 2≤1 / 2)
 (ht_le:t1≤2∧t2≤2∧t3≤2∧t4≤2) :
 w0+(w1+w2+w3+w4)+(w12+w23+w34+w41)≤12:=by
 have a:(min (a1:ℚ) a2+min (a2:ℚ) a3+min (a3:ℚ) a4+min (a4:ℚ) a1)+
  ((if a1=3 then (1:ℚ) else 0)+(if a2=3 then 1 else 0)+(if a3=3 then 1 else 0)+(if a4=3 then 1 else 0))≤
  (a1:ℚ)+a2+a3+a4:=by
  have hn:min a1 a2+min a2 a3+min a3 a4+min a4 a1+
   ((if a1=3 then 1 else 0)+(if a2=3 then 1 else 0)+(if a3=3 then 1 else 0)+(if a4=3 then 1 else 0))≤
   a1+a2+a3+a4:=by
   have ha1_c:a1=0∨a1=1∨a1=2∨a1=3:=by omega
   have ha2_c:a2=0∨a2=1∨a2=2∨a2=3:=by omega
   have ha3_c:a3=0∨a3=1∨a3=2∨a3=3:=by omega
   have ha4_c:a4=0∨a4=1∨a4=2∨a4=3:=by omega
   have hmin:∀ x y:ℕ,2*min x y≤ x+y:=fun x y=>by omega
   by_cases h1:a1=3 <;> by_cases h2:a2=3 <;> by_cases h3:a3=3 <;> by_cases h4:a4=3 <;>
    simp[h1,h2,h3,h4] <;> omega
  have hq:((min a1 a2+min a2 a3+min a3 a4+min a4 a1+
   ((if a1=3 then 1 else 0)+(if a2=3 then 1 else 0)+(if a3=3 then 1 else 0)+(if a4=3 then 1 else 0)):ℕ):ℚ)≤
   ((a1+a2+a3+a4:ℕ):ℚ):=Nat.cast_le.mpr hn
  simp only[Nat.cast_add,Nat.cast_min,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at hq;exact hq
 have b:(u12:ℚ)+u23+u34+u41=(t0:ℚ)+t1+t2+t3+t4:=by exact_mod_cast hB_cnt
 let c12:ℚ:=if u12=3 then 1 / 4 else 0
 let c23:ℚ:=if u23=3 then 1 / 4 else 0
 let c34:ℚ:=if u34=3 then 1 / 4 else 0
 let c41:ℚ:=if u41=3 then 1 / 4 else 0
 have c:0≤ c12:=by dsimp[c12];split_ifs <;> norm_num
 have d:0≤ c23:=by dsimp[c23];split_ifs <;> norm_num
 have e:0≤ c34:=by dsimp[c34];split_ifs <;> norm_num
 have f:0≤ c41:=by dsimp[c41];split_ifs <;> norm_num
 have g:c12≤1 / 4:=by dsimp[c12];split_ifs <;> norm_num
 have j:c23≤1 / 4:=by dsimp[c23];split_ifs <;> norm_num
 have l:c34≤1 / 4:=by dsimp[c34];split_ifs <;> norm_num
 have m:c41≤1 / 4:=by dsimp[c41];split_ifs <;> norm_num
 have n:w1+((a1:ℚ)+t1) / 2+(c41+c12)≤5 / 2+if a1=3 then 1 / 2 else 0:=by
  by_cases hr:u41=3
  · have k41:=hu3_41 hr;have o:c41=1 / 4:=if_pos hr
    by_cases hs:u12=3
    · have p:c12=1 / 4:=if_pos hs;rw[k41.2.1,if_neg (by omega)];linarith
    · have p:c12=0:=if_neg hs;rw[k41.2.1,if_neg (by omega)];linarith
  · have o:c41=0:=if_neg hr
    by_cases hs:u12=3
    · have k12:=hu3_12 hs;have p:c12=1 / 4:=if_pos hs;rw[k12.1,if_neg (by omega)];linarith
    · have p:c12=0:=if_neg hs;linarith
 have q:w2+((a2:ℚ)+t2) / 2+(c12+c23)≤5 / 2+if a2=3 then 1 / 2 else 0:=by
  by_cases hs:u12=3
  · have k12:=hu3_12 hs;have p:c12=1 / 4:=if_pos hs
    by_cases ht:u23=3
    · have r:c23=1 / 4:=if_pos ht;rw[k12.2.1,if_neg (by omega)];linarith
    · have r:c23=0:=if_neg ht;rw[k12.2.1,if_neg (by omega)];linarith
  · have p:c12=0:=if_neg hs
    by_cases ht:u23=3
    · have k23:=hu3_23 ht;have r:c23=1 / 4:=if_pos ht;rw[k23.1,if_neg (by omega)];linarith
    · have r:c23=0:=if_neg ht;linarith
 have s:w3+((a3:ℚ)+t3) / 2+(c23+c34)≤5 / 2+if a3=3 then 1 / 2 else 0:=by
  by_cases ht:u23=3
  · have k23:=hu3_23 ht;have r:c23=1 / 4:=if_pos ht
    by_cases hu:u34=3
    · have t:c34=1 / 4:=if_pos hu;rw[k23.2.1,if_neg (by omega)];linarith
    · have t:c34=0:=if_neg hu;rw[k23.2.1,if_neg (by omega)];linarith
  · have r:c23=0:=if_neg ht
    by_cases hu:u34=3
    · have k34:=hu3_34 hu;have t:c34=1 / 4:=if_pos hu;rw[k34.1,if_neg (by omega)];linarith
    · have t:c34=0:=if_neg hu;linarith
 have u:w4+((a4:ℚ)+t4) / 2+(c34+c41)≤5 / 2+if a4=3 then 1 / 2 else 0:=by
  by_cases hu:u34=3
  · have k34:=hu3_34 hu;have t:c34=1 / 4:=if_pos hu
    by_cases hr:u41=3
    · have o:c41=1 / 4:=if_pos hr;rw[k34.2.1,if_neg (by omega)];linarith
    · have o:c41=0:=if_neg hr;rw[k34.2.1,if_neg (by omega)];linarith
  · have t:c34=0:=if_neg hu
    by_cases hr:u41=3
    · have k41:=hu3_41 hr;have o:c41=1 / 4:=if_pos hr;rw[k41.1,if_neg (by omega)];linarith
    · have o:c41=0:=if_neg hr;linarith
 have v:(if u12=3 then (1 / 2:ℚ) else 0)=2*c12:=by dsimp[c12];split_ifs <;> norm_num
 have w:(if u23=3 then (1 / 2:ℚ) else 0)=2*c23:=by dsimp[c23];split_ifs <;> norm_num
 have z:(if u34=3 then (1 / 2:ℚ) else 0)=2*c34:=by dsimp[c34];split_ifs <;> norm_num
 have he4:(if u41=3 then (1 / 2:ℚ) else 0)=2*c41:=by dsimp[c41];split_ifs <;> norm_num
 rw[v] at hw12;rw[w] at hw23;rw[z] at hw34;rw[he4] at hw41;by_cases he:eps
 · rw[if_pos he] at hw0
   have ⟨ht0e,ha1e,ha2e,ha3e,ha4e⟩:=heps_a he;rw[ha1e] at n;rw[ha2e] at q;rw[ha3e] at s;rw[ha4e] at u;rw[ha1e,ha2e,ha3e,ha4e] at a;norm_num at n q s u a;rw[ha1e,ha2e] at hw12;rw[ha2e,ha3e] at hw23;rw[ha3e,ha4e] at hw34;rw[ha4e,ha1e] at hw41;norm_num at hw12 hw23 hw34 hw41;by_cases hv:u12=3∨u23=3∨u34=3∨u41=3
   · have hh1:w1+(t1:ℚ) / 2+2*(c41+c12)≤5 / 2:=by
      by_cases hr:u41=3
      · linarith only [(hu3_41 hr).2.2.2,m,g]
      · have hc:c41=0:=by dsimp[c41];rw[if_neg hr]
        by_cases hs:u12=3
        · linarith only [(hu3_12 hs).2.2.1,hc,g]
        · have hd:c12=0:=by dsimp[c12];rw[if_neg hs]
          rw[hc,hd] at n ⊢;norm_num at n ⊢;exact n
     have hh2:w2+(t2:ℚ) / 2+2*(c12+c23)≤5 / 2:=by
      by_cases hs:u12=3
      · linarith only [(hu3_12 hs).2.2.2,g,j]
      · have hd:c12=0:=by dsimp[c12];rw[if_neg hs]
        by_cases ht:u23=3
        · linarith only [(hu3_23 ht).2.2.1,hd,j]
        · have hg:c23=0:=by dsimp[c23];rw[if_neg ht]
          rw[hd,hg] at q ⊢;norm_num at q ⊢;exact q
     have hh3:w3+(t3:ℚ) / 2+2*(c23+c34)≤5 / 2:=by
      by_cases ht:u23=3
      · linarith only [(hu3_23 ht).2.2.2,j,l]
      · have hg:c23=0:=by dsimp[c23];rw[if_neg ht]
        by_cases hu:u34=3
        · linarith only [(hu3_34 hu).2.2.1,hg,l]
        · have hi:c34=0:=by dsimp[c34];rw[if_neg hu]
          rw[hg,hi] at s ⊢;norm_num at s ⊢;exact s
     have hh4:w4+(t4:ℚ) / 2+2*(c34+c41)≤5 / 2:=by
      by_cases hu:u34=3
      · linarith only [(hu3_34 hu).2.2.2,l,m]
      · have hi:c34=0:=by dsimp[c34];rw[if_neg hu]
        by_cases hr:u41=3
        · linarith only [(hu3_41 hr).2.2.1,hi,m]
        · have hc:c41=0:=by dsimp[c41];rw[if_neg hr]
          rw[hi,hc] at u ⊢;norm_num at u ⊢;exact u
     have hk:(1 / 4:ℚ)≤ c12+c23+c34+c41:=by
      rcases hv with h | h | h | h
      · have:c12=1 / 4:=by dsimp[c12];rw[if_pos h]
        linarith only [this,d,e,f]
      · have:c23=1 / 4:=by dsimp[c23];rw[if_pos h]
        linarith only [this,c,e,f]
      · have:c34=1 / 4:=by dsimp[c34];rw[if_pos h]
        linarith only [this,c,d,f]
      · have:c41=1 / 4:=by dsimp[c41];rw[if_pos h]
        linarith only [this,c,d,e]
     have hl:(t0:ℚ)=1:=by exact_mod_cast ht0e
     linarith only [hw0,hh1,hh2,hh3,hh4,hw12,hw23,hw34,hw41,b,hk,hl]
   · push Not at hv
     have hd:c12=0:=if_neg hv.1;have hg:c23=0:=if_neg hv.2.1;have hi:c34=0:=if_neg hv.2.2.1;have hc:c41=0:=if_neg hv.2.2.2;rw[hc,hd] at n;rw[hd,hg] at q;rw[hg,hi] at s;rw[hi,hc] at u;rw[hd] at hw12;rw[hg] at hw23;rw[hi] at hw34;rw[hc] at hw41;by_cases hw:t1=0∨t1=2∨t2=0∨t2=2∨t3=0∨t3=2∨t4=0∨t4=2
     · rcases hw with h | h | h | h | h | h | h | h
       · have h':=ht0_1 h ha1e;rw[h] at n;norm_num at n;linarith only [hw0,h',q,s,u,hw12,hw23,hw34,hw41,b,show (t1:ℚ)=0 by exact_mod_cast h]
       · have h':=ht2_1 h ha1e;rw[h] at h' n;norm_num at h' n;linarith only [hw0,h',q,s,u,hw12,hw23,hw34,hw41,b,show (t1:ℚ)=2 by exact_mod_cast h]
       · have h':=ht0_2 h ha2e;rw[h] at q;norm_num at q;linarith only [hw0,n,h',s,u,hw12,hw23,hw34,hw41,b,show (t2:ℚ)=0 by exact_mod_cast h]
       · have h':=ht2_2 h ha2e;rw[h] at h' q;norm_num at h' q;linarith only [hw0,n,h',s,u,hw12,hw23,hw34,hw41,b,show (t2:ℚ)=2 by exact_mod_cast h]
       · have h':=ht0_3 h ha3e;rw[h] at s;norm_num at s;linarith only [hw0,n,q,h',u,hw12,hw23,hw34,hw41,b,show (t3:ℚ)=0 by exact_mod_cast h]
       · have h':=ht2_3 h ha3e;rw[h] at h' s;norm_num at h' s;linarith only [hw0,n,q,h',u,hw12,hw23,hw34,hw41,b,show (t3:ℚ)=2 by exact_mod_cast h]
       · have h':=ht0_4 h ha4e;rw[h] at u;norm_num at u;linarith only [hw0,n,q,s,h',hw12,hw23,hw34,hw41,b,show (t4:ℚ)=0 by exact_mod_cast h]
       · have h':=ht2_4 h ha4e;rw[h] at h' u;norm_num at h' u;linarith only [hw0,n,q,s,h',hw12,hw23,hw34,hw41,b,show (t4:ℚ)=2 by exact_mod_cast h]
     · push Not at hw
       have ht11:t1=1:=by omega
       have ht21:t2=1:=by omega
       have ht31:t3=1:=by omega
       have ht41:t4=1:=by omega
       have hu1:u12=1∨u23=1∨u34=1∨u41=1:=by omega
       rcases hu1 with h | h | h | h
       · have h':=hu1_12 h ha1e ha2e;linarith only [hw0,n,q,s,u,h',hw23,hw34,hw41,b,show (u12:ℚ)=1 by exact_mod_cast h]
       · have h':=hu1_23 h ha2e ha3e;linarith only [hw0,n,q,s,u,hw12,h',hw34,hw41,b,show (u23:ℚ)=1 by exact_mod_cast h]
       · have h':=hu1_34 h ha3e ha4e;linarith only [hw0,n,q,s,u,hw12,hw23,h',hw41,b,show (u34:ℚ)=1 by exact_mod_cast h]
       · have h':=hu1_41 h ha4e ha1e;linarith only [hw0,n,q,s,u,hw12,hw23,hw34,h',b,show (u41:ℚ)=1 by exact_mod_cast h]
 · rw[if_neg he,add_zero] at hw0
   have ho:∀ k:ℕ,(if k=3 then (1 / 2:ℚ) else 0)=(1 / 2:ℚ)*(if k=3 then 1 else 0):=
    fun k=>by split_ifs <;> norm_num
   rw[ho a1] at n;rw[ho a2] at q;rw[ho a3] at s;rw[ho a4] at u;have hp:w0+(w1+w2+w3+w4)+(w12+w23+w34+w41)≤
    12+(1 / 2:ℚ)*(((min (a1:ℚ) a2)+min (a2:ℚ) a3+min (a3:ℚ) a4+min (a4:ℚ) a1)+
     ((if a1=3 then (1:ℚ) else 0)+(if a2=3 then 1 else 0)+(if a3=3 then 1 else 0)+(if a4=3 then 1 else 0)) -
     ((a1:ℚ)+a2+a3+a4)):=by
    linarith only [hw0,n,q,s,u,hw12,hw23,hw34,hw41,b]
   linarith only [hp,a]
lemma z4c {α:Type*} [DecidableEq α] {a b c d:α}
 (hab:a≠ b) (hcd:c≠ d) (hdist:a≠ c∧a≠ d∧b≠ c∧b≠ d)
 {T:Finset α} (hTC:T⊆({a,b,c,d}:Finset α))
 (hna:¬(({a,b}:Finset α)⊆T)) (hcd_ne:(({c,d}:Finset α)∩T).Nonempty) :
 T∈({({c,d}:Finset α),{a,c},{b,c},{b,d},{a,d},{c},{b,c,d},{d},{a,c,d}}:Finset (Finset α)):=by
 have e:a∈T∨a∉T:=em _;have f:b∈T∨b∉T:=em _;have g:c∈T∨c∉T:=em _;have j:d∈T∨d∉T:=em _
 have k:c∈T∨d∈T:=by
  rcases hcd_ne with ⟨y,hy⟩;have ⟨h1,h2⟩:=mem_inter.mp hy;simp only[mem_insert,mem_singleton] at h1;exact h1.elim (fun h=>Or.inl (h ▸ h2)) (fun h=>Or.inr (h ▸ h2))
 have l:¬(a∈T∧b∈T):=fun ⟨ha',hb' ⟩=>hna (fun z hz=>by simp at hz;exact hz.elim (· ▸ ha') (· ▸ hb'))
 have m:∀ S:Finset α,S⊆{a,b,c,d}→
  (a∈T↔a∈S)→(b∈T↔b∈S)→(c∈T↔c∈S)→(d∈T↔d∈S)→ T=S:=by
  intro S hSC hia hib hic hid;ext z;constructor <;> intro hz
  · have n:=hTC hz;simp only[mem_insert,mem_singleton] at n
    rcases n with rfl | rfl | rfl | rfl
    · exact hia.mp hz
    · exact hib.mp hz
    · exact hic.mp hz
    · exact hid.mp hz
  · have n:=hSC hz;simp only[mem_insert,mem_singleton] at n
    rcases n with rfl | rfl | rfl | rfl
    · exact hia.mpr hz
    · exact hib.mpr hz
    · exact hic.mpr hz
    · exact hid.mpr hz
 simp only[mem_insert,mem_singleton];rcases e with ha' | ha' <;> rcases f with hb' | hb' <;> rcases g with hc' | hc' <;> rcases j with hd' | hd'
 · exact absurd ⟨ha',hb' ⟩ l
 · exact absurd ⟨ha',hb' ⟩ l
 · exact absurd ⟨ha',hb' ⟩ l
 · exact absurd ⟨ha',hb' ⟩ l
 · right;right;right;right;right;right;right;right
   exact m {a,c,d} (by intro z hz;simp at hz ⊢;tauto)
    (iff_of_true ha' (by simp)) (iff_of_false hb' (by simp[hab.symm,hdist.2.2.1,hdist.2.2.2]))
    (iff_of_true hc' (by simp)) (iff_of_true hd' (by simp))
 · right;left
   exact m {a,c} (by intro z hz;simp at hz ⊢;tauto)
    (iff_of_true ha' (by simp)) (iff_of_false hb' (by simp[hab.symm,hdist.2.2.1]))
    (iff_of_true hc' (by simp)) (iff_of_false hd' (by simp[hdist.2.1.symm,hcd.symm]))
 · right;right;right;right;left
   exact m {a,d} (by intro z hz;simp at hz ⊢;tauto)
    (iff_of_true ha' (by simp)) (iff_of_false hb' (by simp[hab.symm,hdist.2.2.2]))
    (iff_of_false hc' (by simp[hdist.1.symm,hcd])) (iff_of_true hd' (by simp))
 · exact absurd k (by simp[hc',hd'])
 · right;right;right;right;right;right;left
   exact m {b,c,d} (by intro z hz;simp at hz ⊢;tauto)
    (iff_of_false ha' (by simp[hab,hdist.1,hdist.2.1])) (iff_of_true hb' (by simp))
    (iff_of_true hc' (by simp)) (iff_of_true hd' (by simp))
 · right;right;left
   exact m {b,c} (by intro z hz;simp at hz ⊢;tauto)
    (iff_of_false ha' (by simp[hab,hdist.1])) (iff_of_true hb' (by simp))
    (iff_of_true hc' (by simp)) (iff_of_false hd' (by simp[hdist.2.2.2.symm,hcd.symm]))
 · right;right;right;left
   exact m {b,d} (by intro z hz;simp at hz ⊢;tauto)
    (iff_of_false ha' (by simp[hab,hdist.2.1])) (iff_of_true hb' (by simp))
    (iff_of_false hc' (by simp[hdist.2.2.1.symm,hcd])) (iff_of_true hd' (by simp))
 · exact absurd k (by simp[hc',hd'])
 · left
   exact m {c,d} (by intro z hz;simp at hz ⊢;tauto)
    (iff_of_false ha' (by simp[hdist.1,hdist.2.1])) (iff_of_false hb' (by simp[hdist.2.2.1,hdist.2.2.2]))
    (iff_of_true hc' (by simp)) (iff_of_true hd' (by simp))
 · right;right;right;right;right;left
   exact m {c} (by intro z hz;simp at hz ⊢;tauto)
    (iff_of_false ha' (by simp[hdist.1])) (iff_of_false hb' (by simp[hdist.2.2.1]))
    (iff_of_true hc' (by simp)) (iff_of_false hd' (by simp[hcd.symm]))
 · right;right;right;right;right;right;right;left
   exact m {d} (by intro z hz;simp at hz ⊢;tauto)
    (iff_of_false ha' (by simp[hdist.2.1])) (iff_of_false hb' (by simp[hdist.2.2.2]))
    (iff_of_false hc' (by simp[hcd])) (iff_of_true hd' (by simp))
 · exact absurd k (by simp[hc',hd'])
lemma z4d {α:Type*} [DecidableEq α] {x y1 y2 y3:α}
 (h1:x≠ y1) (h2:x≠ y2) (h3:x≠ y3) :
 ({x,y1,y2,y3}:Finset α)\{y1,y2,y3}={x}:=by
 ext z;simp only[mem_sdiff,mem_insert,mem_singleton];constructor
 · rintro ⟨rfl | rfl | rfl | rfl,h⟩
   · rfl
   · exact absurd (Or.inl rfl) h
   · exact absurd (Or.inr (Or.inl rfl)) h
   · exact absurd (Or.inr (Or.inr rfl)) h
 · rintro rfl;exact ⟨Or.inl rfl,by simp[h1,h2,h3]⟩
lemma z4e {α:Type*} [DecidableEq α] {x1 x2 y1 y2:α}
 (h11:x1≠ y1) (h12:x1≠ y2) (h21:x2≠ y1) (h22:x2≠ y2) :
 ({x1,x2,y1,y2}:Finset α)\{y1,y2}={x1,x2}:=by
 ext z;simp only[mem_sdiff,mem_insert,mem_singleton];constructor
 · rintro ⟨rfl | rfl | rfl | rfl,h⟩
   · exact Or.inl rfl
   · exact Or.inr rfl
   · exact absurd (Or.inl rfl) h
   · exact absurd (Or.inr rfl) h
 · rintro (rfl | rfl)
   · exact ⟨Or.inl rfl,by simp[h11,h12]⟩
   · exact ⟨Or.inr (Or.inl rfl),by simp[h21,h22]⟩
lemma z4f {α:Type*} [DecidableEq α] {a b c d:α}
 (hab:a≠ b) (hcd:c≠ d) (hdist:a≠ c∧a≠ d∧b≠ c∧b≠ d)
 {P Q:Finset α} (hPQ:Disjoint P Q)
 (hPC:P⊆({a,b,c,d}:Finset α)) (hQC:Q⊆({a,b,c,d}:Finset α))
 (hPcd:(P∩{c,d}).Nonempty) (hQab:(Q∩{a,b}).Nonempty)
 (hpq:(#P=1∧#Q=2)∨(#P=2∧#Q=1)) :
 let Ledge:Finset (Finset α):={{c},{b,c,d},{d},{a,c,d}}
 let Lvert:Finset (Finset α):={{c,d},{a,c},{b,c},{b,d},{a,d}}
 (Ledge.filter fun T=>P⊆T∧Disjoint Q T).card=1∧
 (Lvert.filter fun T=>P⊆T∧Disjoint Q T).card=1:=by
 intro Ledge Lvert;have f:∀ (P' Q' e v:Finset α),
  (∀ T∈Ledge,P' ⊆T→ Disjoint Q' T→ T=e)→
  (∀ T∈Lvert,P' ⊆T→ Disjoint Q' T→ T=v)→
  P' ⊆e→ Disjoint Q' e→ P' ⊆v→ Disjoint Q' v→
  e∈Ledge→ v∈Lvert→
  (Ledge.filter fun T=>P' ⊆T∧Disjoint Q' T).card=1∧
  (Lvert.filter fun T=>P' ⊆T∧Disjoint Q' T).card=1:=
  fun P' Q' e v he hv hpe hqe hpv hqv hme hmv=>by
   have h1:Ledge.filter (fun T=>P' ⊆T∧Disjoint Q' T)={e}:=by
    ext T;simp only[mem_filter,mem_singleton];exact ⟨fun ⟨hT,h1,h2⟩=>he T hT h1 h2,fun h=>h ▸ ⟨hme,hpe,hqe⟩⟩
   have h2:Lvert.filter (fun T=>P' ⊆T∧Disjoint Q' T)={v}:=by
    ext T;simp only[mem_filter,mem_singleton];exact ⟨fun ⟨hT,h1,h2⟩=>hv T hT h1 h2,fun h=>h ▸ ⟨hmv,hpv,hqv⟩⟩
   rw[h1,h2,card_singleton,card_singleton];exact ⟨rfl,rfl⟩
 let C:Finset α:={a,b,c,d}
 rcases hpq with ⟨hp1,hq2⟩ | ⟨hp2,hq1⟩
 · rcases card_eq_one.mp hp1 with ⟨y,hy⟩;subst hy
   have g:y=c∨y=d:=by
    rcases hPcd with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;rw[mem_singleton.mp z1] at z2;simpa using z2
   have j:Q⊆C.erase y:=fun z hz=>mem_erase.mpr ⟨fun h=>disjoint_left.mp hPQ (by simp[h]) hz,hQC hz⟩
   have k:#(C.erase y\Q)=1:=by
    have l:#C=4:=by simp[C,hab,hcd,hdist.1,hdist.2.1,hdist.2.2.1,hdist.2.2.2]
    have:=card_sdiff_add_card_eq_card j
    have m:=card_erase_of_mem (show y∈C by rcases g with rfl | rfl <;> simp[C])
    omega
   rcases card_eq_one.mp k with ⟨u,hu⟩;have n:=mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u);have o:=mem_erase.mp n.1
   have p:Q=(C.erase y).erase u:=by
    ext z;constructor
    · intro hz;exact mem_erase.mpr ⟨fun h=>n.2 (h ▸ hz),j hz⟩
    · intro hz;by_contra hzQ;exact (mem_erase.mp hz).1 (mem_singleton.mp (hu ▸ mem_sdiff.mpr ⟨(mem_erase.mp hz).2,hzQ⟩))
   rcases g with hye | hye <;> rw[hye] at p o ⊢
   · have q:u=a∨u=b∨u=d:=by
      have:=o.2;simp only[C,mem_insert,mem_singleton] at this
      rcases this with hu' | hu' | hu' | hu';exact Or.inl hu';exact Or.inr (Or.inl hu');exact absurd hu' o.1;exact Or.inr (Or.inr hu')
     rcases q with hu' | hu' | hu' <;> rw[hu'] at p
     · have r:Q={b,d}:=by
        ext z;rw[p];simp only[mem_erase,C,mem_insert,mem_singleton]
        constructor
        · rintro ⟨h1,h2,rfl | rfl | rfl | rfl⟩;exact absurd rfl h1;exact Or.inl rfl;exact absurd rfl h2;exact Or.inr rfl
        · rintro (rfl | rfl);exact ⟨hab.symm,hdist.2.2.1,Or.inr (Or.inl rfl)⟩;exact ⟨hdist.2.1.symm,hcd.symm,Or.inr (Or.inr (Or.inr rfl))⟩
       rw[r]
       refine f _ _ {c} {a,c} ?_ ?_ (by simp) ?_ (by simp) ?_ (by simp[Ledge]) (by simp[Lvert])
       · intro T hT hp hq;simp only[Ledge,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl
         · rfl
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{b,d} by simp))
         · exact absurd (hp (show c∈{c} by simp)) (by simp[hcd])
         · exact absurd (by simp) (disjoint_left.mp hq (show d∈{b,d} by simp))
       · intro T hT hp hq;simp only[Lvert,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl | rfl
         · exact absurd (by simp) (disjoint_left.mp hq (show d∈{b,d} by simp))
         · rfl
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{b,d} by simp))
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{b,d} by simp))
         · exact absurd (by simp) (disjoint_left.mp hq (show d∈{b,d} by simp))
       · simp[disjoint_left,hdist.2.2.1,hcd.symm]
       · simp[disjoint_left,hab.symm,hdist.2.1.symm,hdist.2.2.1,hcd.symm]
     · have r:Q={a,d}:=by
        ext z;rw[p];simp only[mem_erase,C,mem_insert,mem_singleton]
        constructor
        · rintro ⟨h1,h2,rfl | rfl | rfl | rfl⟩;exact Or.inl rfl;exact absurd rfl h1;exact absurd rfl h2;exact Or.inr rfl
        · rintro (rfl | rfl);exact ⟨hab,hdist.1,Or.inl rfl⟩;exact ⟨hdist.2.2.2.symm,hcd.symm,Or.inr (Or.inr (Or.inr rfl))⟩
       rw[r]
       refine f _ _ {c} {b,c} ?_ ?_ (by simp) ?_ (by simp) ?_ (by simp[Ledge]) (by simp[Lvert])
       · intro T hT hp hq;simp only[Ledge,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl
         · rfl
         · exact absurd (by simp) (disjoint_left.mp hq (show d∈{a,d} by simp))
         · exact absurd (hp (show c∈{c} by simp)) (by simp[hcd])
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a,d} by simp))
       · intro T hT hp hq;simp only[Lvert,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl | rfl
         · exact absurd (by simp) (disjoint_left.mp hq (show d∈{a,d} by simp))
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a,d} by simp))
         · rfl
         · exact absurd (by simp) (disjoint_left.mp hq (show d∈{a,d} by simp))
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a,d} by simp))
       · simp[disjoint_left,hdist.1,hcd.symm]
       · simp[disjoint_left,hab,hdist.1,hdist.2.2.2.symm,hcd.symm]
     · have r:Q={a,b}:=by
        ext z;rw[p];simp only[mem_erase,C,mem_insert,mem_singleton]
        constructor
        · rintro ⟨h1,h2,rfl | rfl | rfl | rfl⟩;exact Or.inl rfl;exact Or.inr rfl;exact absurd rfl h2;exact absurd rfl h1
        · rintro (rfl | rfl);exact ⟨hdist.2.1,hdist.1,Or.inl rfl⟩;exact ⟨hdist.2.2.2,hdist.2.2.1,Or.inr (Or.inl rfl)⟩
       rw[r]
       refine f _ _ {c} {c,d} ?_ ?_ (by simp) ?_ (by simp) ?_ (by simp[Ledge]) (by simp[Lvert])
       · intro T hT hp hq;simp only[Ledge,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl
         · rfl
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{a,b} by simp))
         · exact absurd (hp (show c∈{c} by simp)) (by simp[hcd])
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a,b} by simp))
       · intro T hT hp hq;simp only[Lvert,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl | rfl
         · rfl
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a,b} by simp))
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{a,b} by simp))
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{a,b} by simp))
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a,b} by simp))
       · simp[disjoint_left,hdist.1,hdist.2.2.1]
       · simp[disjoint_left,hdist.1,hdist.2.1,hdist.2.2.1,hdist.2.2.2]
   · have s:u=a∨u=b∨u=c:=by
      have:=o.2;simp only[C,mem_insert,mem_singleton] at this
      rcases this with hu' | hu' | hu' | hu';exact Or.inl hu';exact Or.inr (Or.inl hu');exact Or.inr (Or.inr hu');exact absurd hu' o.1
     rcases s with hu' | hu' | hu' <;> rw[hu'] at p
     · have r:Q={b,c}:=by
        ext z;rw[p];simp only[mem_erase,C,mem_insert,mem_singleton]
        constructor
        · rintro ⟨h1,h2,rfl | rfl | rfl | rfl⟩;exact absurd rfl h1;exact Or.inl rfl;exact Or.inr rfl;exact absurd rfl h2
        · rintro (rfl | rfl);exact ⟨hab.symm,hdist.2.2.2,Or.inr (Or.inl rfl)⟩;exact ⟨hdist.1.symm,hcd,Or.inr (Or.inr (Or.inl rfl))⟩
       rw[r]
       refine f _ _ {d} {a,d} ?_ ?_ (by simp) ?_ (by simp) ?_ (by simp[Ledge]) (by simp[Lvert])
       · intro T hT hp hq;simp only[Ledge,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl
         · exact absurd (hp (show d∈{d} by simp)) (by simp[hcd.symm])
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{b,c} by simp))
         · rfl
         · exact absurd (by simp) (disjoint_left.mp hq (show c∈{b,c} by simp))
       · intro T hT hp hq;simp only[Lvert,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl | rfl
         · exact absurd (by simp) (disjoint_left.mp hq (show c∈{b,c} by simp))
         · exact absurd (by simp) (disjoint_left.mp hq (show c∈{b,c} by simp))
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{b,c} by simp))
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{b,c} by simp))
         · rfl
       · simp[disjoint_left,hdist.2.2.2,hcd]
       · simp[disjoint_left,hab.symm,hdist.2.2.2,hdist.1.symm,hcd]
     · have r:Q={a,c}:=by
        ext z;rw[p];simp only[mem_erase,C,mem_insert,mem_singleton]
        constructor
        · rintro ⟨h1,h2,rfl | rfl | rfl | rfl⟩;exact Or.inl rfl;exact absurd rfl h1;exact Or.inr rfl;exact absurd rfl h2
        · rintro (rfl | rfl);exact ⟨hab,hdist.2.1,Or.inl rfl⟩;exact ⟨hdist.2.2.1.symm,hcd,Or.inr (Or.inr (Or.inl rfl))⟩
       rw[r]
       refine f _ _ {d} {b,d} ?_ ?_ (by simp) ?_ (by simp) ?_ (by simp[Ledge]) (by simp[Lvert])
       · intro T hT hp hq;simp only[Ledge,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl
         · exact absurd (hp (show d∈{d} by simp)) (by simp[hcd.symm])
         · exact absurd (by simp) (disjoint_left.mp hq (show c∈{a,c} by simp))
         · rfl
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a,c} by simp))
       · intro T hT hp hq;simp only[Lvert,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl | rfl
         · exact absurd (by simp) (disjoint_left.mp hq (show c∈{a,c} by simp))
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a,c} by simp))
         · exact absurd (by simp) (disjoint_left.mp hq (show c∈{a,c} by simp))
         · rfl
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a,c} by simp))
       · simp[disjoint_left,hdist.2.1,hcd]
       · simp[disjoint_left,hab,hdist.2.1,hdist.2.2.1.symm,hcd]
     · have r:Q={a,b}:=by
        ext z;rw[p];simp only[mem_erase,C,mem_insert,mem_singleton]
        constructor
        · rintro ⟨h1,h2,rfl | rfl | rfl | rfl⟩;exact Or.inl rfl;exact Or.inr rfl;exact absurd rfl h1;exact absurd rfl h2
        · rintro (rfl | rfl);exact ⟨hdist.1,hdist.2.1,Or.inl rfl⟩;exact ⟨hdist.2.2.1,hdist.2.2.2,Or.inr (Or.inl rfl)⟩
       rw[r]
       refine f _ _ {d} {c,d} ?_ ?_ (by simp) ?_ (by simp) ?_ (by simp[Ledge]) (by simp[Lvert])
       · intro T hT hp hq;simp only[Ledge,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl
         · exact absurd (hp (show d∈{d} by simp)) (by simp[hcd.symm])
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{a,b} by simp))
         · rfl
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a,b} by simp))
       · intro T hT hp hq;simp only[Lvert,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl | rfl
         · rfl
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a,b} by simp))
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{a,b} by simp))
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{a,b} by simp))
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a,b} by simp))
       · simp[disjoint_left,hdist.2.1,hdist.2.2.2]
       · simp[disjoint_left,hdist.1,hdist.2.1,hdist.2.2.1,hdist.2.2.2]
 · rcases card_eq_one.mp hq1 with ⟨x,hx⟩;subst hx
   have t:x=a∨x=b:=by
    rcases hQab with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;rw[mem_singleton.mp z1] at z2;simpa using z2
   have j:P⊆C.erase x:=fun z hz=>mem_erase.mpr ⟨fun h=>disjoint_left.mp hPQ hz (by simp[h]),hPC hz⟩
   have w:#(C.erase x\P)=1:=by
    have l:#C=4:=by simp[C,hab,hcd,hdist.1,hdist.2.1,hdist.2.2.1,hdist.2.2.2]
    have:=card_sdiff_add_card_eq_card j
    have m:=card_erase_of_mem (show x∈C by rcases t with rfl | rfl <;> simp[C])
    omega
   rcases card_eq_one.mp w with ⟨u,hu⟩;have n:=mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u);have o:=mem_erase.mp n.1
   have ha:P=(C.erase x).erase u:=by
    ext z;constructor
    · intro hz;exact mem_erase.mpr ⟨fun h=>n.2 (h ▸ hz),j hz⟩
    · intro hz;by_contra hzP;exact (mem_erase.mp hz).1 (mem_singleton.mp (hu ▸ mem_sdiff.mpr ⟨(mem_erase.mp hz).2,hzP⟩))
   rcases t with hxe | hxe <;> rw[hxe] at ha o ⊢
   · have hua:u=b∨u=c∨u=d:=by
      have:=o.2;simp only[C,mem_insert,mem_singleton] at this
      rcases this with hu' | hu' | hu' | hu';exact absurd hu' o.1;exact Or.inl hu';exact Or.inr (Or.inl hu');exact Or.inr (Or.inr hu')
     rcases hua with hu' | hu' | hu' <;> rw[hu'] at ha
     · have hc:P={c,d}:=by
        ext z;rw[ha];simp only[mem_erase,C,mem_insert,mem_singleton]
        constructor
        · rintro ⟨h1,h2,rfl | rfl | rfl | rfl⟩;exact absurd rfl h2;exact absurd rfl h1;exact Or.inl rfl;exact Or.inr rfl
        · rintro (rfl | rfl);exact ⟨hdist.2.2.1.symm,hdist.1.symm,Or.inr (Or.inr (Or.inl rfl))⟩;exact ⟨hdist.2.2.2.symm,hdist.2.1.symm,Or.inr (Or.inr (Or.inr rfl))⟩
       rw[hc]
       refine f _ _ {b,c,d} {c,d} ?_ ?_ (by intro z hz;simp at hz ⊢;exact Or.inr hz) ?_ (Finset.Subset.refl _) ?_ (by simp[Ledge]) (by simp[Lvert])
       · intro T hT hp hq;simp only[Ledge,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl
         · exact absurd (hp (show d∈{c,d} by simp)) (by simp[hcd.symm])
         · rfl
         · exact absurd (hp (show c∈{c,d} by simp)) (by simp[hcd])
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a} by simp))
       · intro T hT hp hq;simp only[Lvert,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl | rfl
         · rfl
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a} by simp))
         · exact absurd (hp (show d∈{c,d} by simp)) (by simp[hdist.2.2.2.symm,hcd.symm])
         · exact absurd (hp (show c∈{c,d} by simp)) (by simp[hdist.2.2.1.symm,hcd])
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a} by simp))
       · simp[disjoint_left,hab,hdist.1,hdist.2.1]
       · simp[disjoint_left,hdist.1,hdist.2.1]
     · have hc:P={b,d}:=by
        ext z;rw[ha];simp only[mem_erase,C,mem_insert,mem_singleton]
        constructor
        · rintro ⟨h1,h2,rfl | rfl | rfl | rfl⟩;exact absurd rfl h2;exact Or.inl rfl;exact absurd rfl h1;exact Or.inr rfl
        · rintro (rfl | rfl);exact ⟨hdist.2.2.1,hab.symm,Or.inr (Or.inl rfl)⟩;exact ⟨hcd.symm,hdist.2.1.symm,Or.inr (Or.inr (Or.inr rfl))⟩
       rw[hc]
       refine f _ _ {b,c,d} {b,d} ?_ ?_ (by intro z hz;simp at hz ⊢;rcases hz with rfl | rfl <;> simp) ?_ (Finset.Subset.refl _) ?_ (by simp[Ledge]) (by simp[Lvert])
       · intro T hT hp hq;simp only[Ledge,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl
         · exact absurd (hp (show b∈{b,d} by simp)) (by simp[hdist.2.2.1])
         · rfl
         · exact absurd (hp (show b∈{b,d} by simp)) (by simp[hdist.2.2.2])
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a} by simp))
       · intro T hT hp hq;simp only[Lvert,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl | rfl
         · exact absurd (hp (show b∈{b,d} by simp)) (by simp[hdist.2.2.1,hdist.2.2.2])
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a} by simp))
         · exact absurd (hp (show d∈{b,d} by simp)) (by simp[hdist.2.2.2.symm,hcd.symm])
         · rfl
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a} by simp))
       · simp[disjoint_left,hab,hdist.1,hdist.2.1]
       · simp[disjoint_left,hab,hdist.2.1]
     · have hc:P={b,c}:=by
        ext z;rw[ha];simp only[mem_erase,C,mem_insert,mem_singleton]
        constructor
        · rintro ⟨h1,h2,rfl | rfl | rfl | rfl⟩;exact absurd rfl h2;exact Or.inl rfl;exact Or.inr rfl;exact absurd rfl h1
        · rintro (rfl | rfl);exact ⟨hdist.2.2.2,hab.symm,Or.inr (Or.inl rfl)⟩;exact ⟨hcd,hdist.1.symm,Or.inr (Or.inr (Or.inl rfl))⟩
       rw[hc]
       refine f _ _ {b,c,d} {b,c} ?_ ?_ (by intro z hz;simp at hz ⊢;rcases hz with rfl | rfl <;> simp) ?_ (Finset.Subset.refl _) ?_ (by simp[Ledge]) (by simp[Lvert])
       · intro T hT hp hq;simp only[Ledge,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl
         · exact absurd (hp (show b∈{b,c} by simp)) (by simp[hdist.2.2.1])
         · rfl
         · exact absurd (hp (show b∈{b,c} by simp)) (by simp[hdist.2.2.2])
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a} by simp))
       · intro T hT hp hq;simp only[Lvert,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl | rfl
         · exact absurd (hp (show b∈{b,c} by simp)) (by simp[hdist.2.2.1,hdist.2.2.2])
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a} by simp))
         · rfl
         · exact absurd (hp (show c∈{b,c} by simp)) (by simp[hdist.2.2.1.symm,hcd])
         · exact absurd (by simp) (disjoint_left.mp hq (show a∈{a} by simp))
       · simp[disjoint_left,hab,hdist.1,hdist.2.1]
       · simp[disjoint_left,hab,hdist.1]
   · have hub:u=a∨u=c∨u=d:=by
      have:=o.2;simp only[C,mem_insert,mem_singleton] at this
      rcases this with hu' | hu' | hu' | hu';exact Or.inl hu';exact absurd hu' o.1;exact Or.inr (Or.inl hu');exact Or.inr (Or.inr hu')
     rcases hub with hu' | hu' | hu' <;> rw[hu'] at ha
     · have hc:P={c,d}:=by
        ext z;rw[ha];simp only[mem_erase,C,mem_insert,mem_singleton]
        constructor
        · rintro ⟨h1,h2,rfl | rfl | rfl | rfl⟩;exact absurd rfl h1;exact absurd rfl h2;exact Or.inl rfl;exact Or.inr rfl
        · rintro (rfl | rfl);exact ⟨hdist.1.symm,hdist.2.2.1.symm,Or.inr (Or.inr (Or.inl rfl))⟩;exact ⟨hdist.2.1.symm,hdist.2.2.2.symm,Or.inr (Or.inr (Or.inr rfl))⟩
       rw[hc]
       refine f _ _ {a,c,d} {c,d} ?_ ?_ (by intro z hz;simp at hz ⊢;exact Or.inr hz) ?_ (Finset.Subset.refl _) ?_ (by simp[Ledge]) (by simp[Lvert])
       · intro T hT hp hq;simp only[Ledge,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl
         · exact absurd (hp (show d∈{c,d} by simp)) (by simp[hcd.symm])
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{b} by simp))
         · exact absurd (hp (show c∈{c,d} by simp)) (by simp[hcd])
         · rfl
       · intro T hT hp hq;simp only[Lvert,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl | rfl
         · rfl
         · exact absurd (hp (show d∈{c,d} by simp)) (by simp[hdist.2.1.symm,hcd.symm])
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{b} by simp))
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{b} by simp))
         · exact absurd (hp (show c∈{c,d} by simp)) (by simp[hdist.1.symm,hcd])
       · simp[disjoint_left,hab.symm,hdist.2.2.1,hdist.2.2.2]
       · simp[disjoint_left,hdist.2.2.1,hdist.2.2.2]
     · have hc:P={a,d}:=by
        ext z;rw[ha];simp only[mem_erase,C,mem_insert,mem_singleton]
        constructor
        · rintro ⟨h1,h2,rfl | rfl | rfl | rfl⟩;exact Or.inl rfl;exact absurd rfl h2;exact absurd rfl h1;exact Or.inr rfl
        · rintro (rfl | rfl);exact ⟨hdist.1,hab,Or.inl rfl⟩;exact ⟨hcd.symm,hdist.2.2.2.symm,Or.inr (Or.inr (Or.inr rfl))⟩
       rw[hc]
       refine f _ _ {a,c,d} {a,d} ?_ ?_ (by intro z hz;simp at hz ⊢;rcases hz with rfl | rfl <;> simp) ?_ (Finset.Subset.refl _) ?_ (by simp[Ledge]) (by simp[Lvert])
       · intro T hT hp hq;simp only[Ledge,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl
         · exact absurd (hp (show a∈{a,d} by simp)) (by simp[hdist.1])
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{b} by simp))
         · exact absurd (hp (show a∈{a,d} by simp)) (by simp[hdist.2.1])
         · rfl
       · intro T hT hp hq;simp only[Lvert,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl | rfl
         · exact absurd (hp (show a∈{a,d} by simp)) (by simp[hdist.1,hdist.2.1])
         · exact absurd (hp (show d∈{a,d} by simp)) (by simp[hdist.2.1.symm,hcd.symm])
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{b} by simp))
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{b} by simp))
         · rfl
       · simp[disjoint_left,hab.symm,hdist.2.2.1,hdist.2.2.2]
       · simp[disjoint_left,hab.symm,hdist.2.2.2]
     · have hc:P={a,c}:=by
        ext z;rw[ha];simp only[mem_erase,C,mem_insert,mem_singleton]
        constructor
        · rintro ⟨h1,h2,rfl | rfl | rfl | rfl⟩;exact Or.inl rfl;exact absurd rfl h2;exact Or.inr rfl;exact absurd rfl h1
        · rintro (rfl | rfl);exact ⟨hdist.2.1,hab,Or.inl rfl⟩;exact ⟨hcd,hdist.2.2.1.symm,Or.inr (Or.inr (Or.inl rfl))⟩
       rw[hc]
       refine f _ _ {a,c,d} {a,c} ?_ ?_ (by intro z hz;simp at hz ⊢;rcases hz with rfl | rfl <;> simp) ?_ (Finset.Subset.refl _) ?_ (by simp[Ledge]) (by simp[Lvert])
       · intro T hT hp hq;simp only[Ledge,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl
         · exact absurd (hp (show a∈{a,c} by simp)) (by simp[hdist.1])
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{b} by simp))
         · exact absurd (hp (show a∈{a,c} by simp)) (by simp[hdist.2.1])
         · rfl
       · intro T hT hp hq;simp only[Lvert,mem_insert,mem_singleton] at hT
         rcases hT with rfl | rfl | rfl | rfl | rfl
         · exact absurd (hp (show a∈{a,c} by simp)) (by simp[hdist.1,hdist.2.1])
         · rfl
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{b} by simp))
         · exact absurd (by simp) (disjoint_left.mp hq (show b∈{b} by simp))
         · exact absurd (hp (show c∈{a,c} by simp)) (by simp[hdist.1.symm,hcd])
       · simp[disjoint_left,hab.symm,hdist.2.2.1,hdist.2.2.2]
       · simp[disjoint_left,hab.symm,hdist.2.2.1]
lemma z50 {α:Type*} [DecidableEq α] {G H:Finset (SRow α)}
 (hG:z4 G) (hsub:H⊆G):z4 H:=
 fun r1 h1 r2 h2 hne=>hG r1 (hsub h1) r2 (hsub h2) hne
def s6C {N:ℕ} (a b c d:ZMod N):Finset (ZMod N):={a,b,c,d}
def s6R2 {N:ℕ} (F:Finset (SRow (ZMod N))):Finset (SRow (ZMod N)):=F.filter fun r=>#r.1=2
def s6V {N:ℕ} (F:Finset (SRow (ZMod N))) (a b c d:ZMod N):Finset (Finset (ZMod N)):=
 (s6C a b c d).powerset.filter fun T=>∀ r∈s6R2 F,¬(r.1⊆T)∧(r.2∩T).Nonempty
def z51 {N:ℕ} (F:Finset (SRow (ZMod N))) (a b c d:ZMod N) (T:Finset (ZMod N)):Finset (SRow (ZMod N)):=
 (F\s6R2 F).filter fun r=>r.1∩s6C a b c d⊆T∧Disjoint r.2 T
def z52 {N:ℕ} (F:Finset (SRow (ZMod N))) (a b c d:ZMod N) (T:Finset (ZMod N)):Finset (SRow (ZMod N)):=
 (z51 F a b c d T).image fun r=>(r.1\s6C a b c d,r.2\s6C a b c d)
def s6Mu {N:ℕ} (F:Finset (SRow (ZMod N))) (a b c d:ZMod N) (T:Finset (ZMod N)):ℚ:=
 ∑ s∈z52 F a b c d T,z5 s
def s6W {N:ℕ} (F:Finset (SRow (ZMod N))) (a b c d:ZMod N) (T:Finset (ZMod N)):ℚ:=
 32*s6Mu F a b c d T - 10
def s6R3 {N:ℕ} (F:Finset (SRow (ZMod N))):Finset (SRow (ZMod N)):=
 (F\s6R2 F).filter fun r=>#r.1=3
def z53 {N:ℕ} (F:Finset (SRow (ZMod N))) (a b c d y x:ZMod N):Finset (SRow (ZMod N)):=
 (s6R3 F).filter fun r=>r.1∩s6C a b c d={y}∧r.2∩s6C a b c d={x}
def z54 {N:ℕ} (F:Finset (SRow (ZMod N))) (a b c d:ZMod N) (T:Finset (ZMod N)):Finset (SRow (ZMod N)):=
 (z51 F a b c d T).filter fun r=>#r.1=3∧#(r.1∩s6C a b c d)+#(r.2∩s6C a b c d)=3
def z55 {N:ℕ} (F:Finset (SRow (ZMod N))) (a b c d:ZMod N) (T:Finset (ZMod N)):Finset (SRow (ZMod N)):=
 (z51 F a b c d T).filter fun r=>#r.1=3∧#(r.1∩s6C a b c d)=2∧#(r.2∩s6C a b c d)=2
private structure S6SideRes {N:ℕ} (F:Finset (SRow (ZMod N))) (a b c d:ZMod N):Prop where
 htot: ∑ r∈F,z5 r=1 / 16+(1 / 16:ℚ)* ∑ T∈s6V F a b c d,s6Mu F a b c d T
 hVsum: ∑ T∈s6V F a b c d,s6W F a b c d T=
  s6W F a b c d {c,d}+(s6W F a b c d {a,c}+s6W F a b c d {b,c}+s6W F a b c d {b,d}+s6W F a b c d {a,d})+
  (s6W F a b c d {c}+s6W F a b c d {b,c,d}+s6W F a b c d {d}+s6W F a b c d {a,c,d})
 hsumMu: ∑ T∈s6V F a b c d,s6W F a b c d T=32* ∑ T∈s6V F a b c d,s6Mu F a b c d T - 90
 ha_le:#(z53 F a b c d c b)≤3∧#(z53 F a b c d c a)≤3∧#(z53 F a b c d d a)≤3∧#(z53 F a b c d d b)≤3
 ha_sum:#(z53 F a b c d c b)+#(z53 F a b c d c a)+#(z53 F a b c d d a)+#(z53 F a b c d d b)≤6
 hB_cnt:#(z54 F a b c d {c})+#(z54 F a b c d {b,c,d})+#(z54 F a b c d {d})+#(z54 F a b c d {a,c,d})=
  #(z54 F a b c d {c,d})+#(z54 F a b c d {a,c})+#(z54 F a b c d {b,c})+#(z54 F a b c d {b,d})+#(z54 F a b c d {a,d})
 ht_le:#(z54 F a b c d {a,c})≤2∧#(z54 F a b c d {b,c})≤2∧#(z54 F a b c d {b,d})≤2∧#(z54 F a b c d {a,d})≤2
 hw1:s6W F a b c d {a,c}+((#(z53 F a b c d c b):ℚ)+#(z54 F a b c d {a,c})) / 2≤5 / 2+if #(z53 F a b c d c b)=3 then 1 / 2 else 0
 hw2:s6W F a b c d {b,c}+((#(z53 F a b c d c a):ℚ)+#(z54 F a b c d {b,c})) / 2≤5 / 2+if #(z53 F a b c d c a)=3 then 1 / 2 else 0
 hw3:s6W F a b c d {b,d}+((#(z53 F a b c d d a):ℚ)+#(z54 F a b c d {b,d})) / 2≤5 / 2+if #(z53 F a b c d d a)=3 then 1 / 2 else 0
 hw4:s6W F a b c d {a,d}+((#(z53 F a b c d d b):ℚ)+#(z54 F a b c d {a,d})) / 2≤5 / 2+if #(z53 F a b c d d b)=3 then 1 / 2 else 0
 hw0:s6W F a b c d {c,d}+(#(z54 F a b c d {c,d}):ℚ) / 2≤2+if (1≤#(z55 F a b c d {c,d})∧#(z54 F a b c d {c,d})=1) then 1 / 2 else 0
 heps_a:(1≤#(z55 F a b c d {c,d})∧#(z54 F a b c d {c,d})=1)→
  #(z54 F a b c d {c,d})=1∧#(z53 F a b c d c b)=0∧#(z53 F a b c d c a)=0∧#(z53 F a b c d d a)=0∧#(z53 F a b c d d b)=0
 ht0:(#(z54 F a b c d {a,c})=0→#(z53 F a b c d c b)=0→ s6W F a b c d {a,c}≤1)∧
  (#(z54 F a b c d {b,c})=0→#(z53 F a b c d c a)=0→ s6W F a b c d {b,c}≤1)∧
  (#(z54 F a b c d {b,d})=0→#(z53 F a b c d d a)=0→ s6W F a b c d {b,d}≤1)∧
  (#(z54 F a b c d {a,d})=0→#(z53 F a b c d d b)=0→ s6W F a b c d {a,d}≤1)
 ht2:(#(z54 F a b c d {a,c})=2→#(z53 F a b c d c b)=0→ s6W F a b c d {a,c}+(#(z54 F a b c d {a,c}):ℚ) / 2≤2)∧
  (#(z54 F a b c d {b,c})=2→#(z53 F a b c d c a)=0→ s6W F a b c d {b,c}+(#(z54 F a b c d {b,c}):ℚ) / 2≤2)∧
  (#(z54 F a b c d {b,d})=2→#(z53 F a b c d d a)=0→ s6W F a b c d {b,d}+(#(z54 F a b c d {b,d}):ℚ) / 2≤2)∧
  (#(z54 F a b c d {a,d})=2→#(z53 F a b c d d b)=0→ s6W F a b c d {a,d}+(#(z54 F a b c d {a,d}):ℚ) / 2≤2)
 hE12:#(z54 F a b c d {c})≤3∧
  s6W F a b c d {c}≤(min #(z53 F a b c d c b) #(z53 F a b c d c a):ℚ) / 2+(#(z54 F a b c d {c}):ℚ) / 2+(if #(z54 F a b c d {c})=3 then (1 / 2:ℚ) else 0)∧
  (#(z54 F a b c d {c})=1→#(z53 F a b c d c b)=0→#(z53 F a b c d c a)=0→ s6W F a b c d {c}≤0)∧
  (#(z54 F a b c d {c})=3→#(z53 F a b c d c b)=0∧#(z53 F a b c d c a)=0∧
   s6W F a b c d {a,c}+(#(z54 F a b c d {a,c}):ℚ) / 2≤1 / 2∧s6W F a b c d {b,c}+(#(z54 F a b c d {b,c}):ℚ) / 2≤1 / 2)
 hE34:#(z54 F a b c d {d})≤3∧
  s6W F a b c d {d}≤(min #(z53 F a b c d d a) #(z53 F a b c d d b):ℚ) / 2+(#(z54 F a b c d {d}):ℚ) / 2+(if #(z54 F a b c d {d})=3 then (1 / 2:ℚ) else 0)∧
  (#(z54 F a b c d {d})=1→#(z53 F a b c d d a)=0→#(z53 F a b c d d b)=0→ s6W F a b c d {d}≤0)∧
  (#(z54 F a b c d {d})=3→#(z53 F a b c d d a)=0∧#(z53 F a b c d d b)=0∧
   s6W F a b c d {b,d}+(#(z54 F a b c d {b,d}):ℚ) / 2≤1 / 2∧s6W F a b c d {a,d}+(#(z54 F a b c d {a,d}):ℚ) / 2≤1 / 2)
set_option maxHeartbeats 12000000 in
lemma z56 {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hbal:∀ r∈F,#r.1=#r.2∧2≤#r.1)
 {r0:SRow (ZMod N)} (hR2_eq:F.filter (fun r=>#r.1=2)={r0})
 {a b c d:ZMod N} (hab:a≠ b) (hcd:c≠ d) (h1_eq:r0.1={a,b}) (h2_eq:r0.2={c,d}) :
 S6SideRes F a b c d:=by
 let R2:=F.filter fun r=>#r.1=2
 have f:r0∈R2:=by change r0∈F.filter _;rw[hR2_eq];simp
 have j:=(mem_filter.mp f).1;have l:#r0.1=2:=(mem_filter.mp f).2;have n:#r0.2=2:=(hbal r0 j).1.symm.trans l
 let C:Finset (ZMod N):={a,b,c,d}
 have o:r0.1∪r0.2=C:=by
  rw[h1_eq,h2_eq];ext z;simp only[C,mem_union,mem_insert,mem_singleton];tauto
 have hh:#C=4:=by
  rw[← o,card_union_of_disjoint (hsub r0 j).2.2,l,n]
 have hk:a≠ c∧a≠ d∧b≠ c∧b≠ d:=by
  have hd:=disjoint_left.mp (hsub r0 j).2.2;rw[h1_eq,h2_eq] at hd
  exact ⟨fun h=>hd (Finset.mem_insert_self a _) (by rw[h];exact Finset.mem_insert_self c _),
   fun h=>hd (Finset.mem_insert_self a _) (by rw[h];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d)),
   fun h=>hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) (by rw[h];exact Finset.mem_insert_self c _),
   fun h=>hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) (by rw[h];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d))⟩
 have hCE:C⊆E:=o ▸ union_subset (hsub r0 j).1 (hsub r0 j).2.1;have hn:=z38 hCE (show R2⊆F from filter_subset _ _) hsub hcross
  (fun r hr=>by
   have hre:r=r0:=mem_singleton.mp (by change r∈F.filter _ at hr;rw[hR2_eq] at hr;exact hr)
   rw[hre];exact ⟨o ▸ subset_union_left,o ▸ subset_union_right⟩)
  (fun r hr=>by
   have hre:r=r0:=mem_singleton.mp (by change r∈F.filter _ at hr;rw[hR2_eq] at hr;exact hr)
   rw[hre];exact ⟨card_pos.mp (by omega),card_pos.mp (by omega)⟩)
 let V:=C.powerset.filter fun T=>∀ r∈R2,¬(r.1⊆T)∧(r.2∩T).Nonempty
 let comp (T:Finset (ZMod N)):=(F\R2).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T
 let res (T:Finset (ZMod N)):=(comp T).image fun r=>(r.1\C,r.2\C)
 let μ (T:Finset (ZMod N)):ℚ:= ∑ s∈res T,z5 s
 let w (T:Finset (ZMod N)):ℚ:=32*μ T - 10
 let T0:Finset (ZMod N):={c,d}
 let T1:Finset (ZMod N):={a,c}
 let T2:Finset (ZMod N):={b,c}
 let T3:Finset (ZMod N):={b,d}
 let T4:Finset (ZMod N):={a,d}
 let E12:Finset (ZMod N):={c}
 let E23:Finset (ZMod N):={b,c,d}
 let E34:Finset (ZMod N):={d}
 let E41:Finset (ZMod N):={a,c,d}
 have hac:∀ T:Finset (ZMod N),T∈V↔T∈({T0,T1,T2,T3,T4,E12,E23,E34,E41}:Finset (Finset (ZMod N))):=by
  intro T;simp only[V,mem_filter,mem_powerset]
  have had:(∀ r∈R2,¬r.1⊆T∧(r.2∩T).Nonempty)↔¬({a,b}⊆T)∧({c,d}∩T).Nonempty:=by
   simp only[show R2={r0} from hR2_eq,mem_singleton,forall_eq,h1_eq,h2_eq]
  rw[had]
  constructor
  · rintro ⟨hTC,hna,hcd_ne⟩;exact z4c hab hcd hk hTC hna hcd_ne
  · intro hT;simp only[mem_insert,mem_singleton] at hT;have hmk:∀ (S:Finset (ZMod N)),S⊆C→(a∉S∨b∉S)→(c∈S∨d∈S)→
     S⊆C∧¬({a,b}⊆S)∧({c,d}∩S).Nonempty:=fun S hSC hna hc=>
     ⟨hSC,fun hs=>hna.elim (fun h=>h (hs (by simp))) (fun h=>h (hs (by simp))),
      hc.elim (fun h=>⟨c,mem_inter.mpr ⟨by simp,h⟩⟩) (fun h=>⟨d,mem_inter.mpr ⟨by simp,h⟩⟩)⟩
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmk T0 (fun z hz=>by simp[C,T0] at hz ⊢;rcases hz with rfl | rfl <;> simp) (Or.inl (by simp[T0,hk.1,hk.2.1])) (Or.inl (by simp[T0]))
    · exact hmk T1 (fun z hz=>by simp[C,T1] at hz ⊢;rcases hz with rfl | rfl <;> simp) (Or.inr (by simp[T1,hab.symm,hk.2.2.1])) (Or.inl (by simp[T1]))
    · exact hmk T2 (fun z hz=>by simp[C,T2] at hz ⊢;rcases hz with rfl | rfl <;> simp) (Or.inl (by simp[T2,hab,hk.1])) (Or.inl (by simp[T2]))
    · exact hmk T3 (fun z hz=>by simp[C,T3] at hz ⊢;rcases hz with rfl | rfl <;> simp) (Or.inl (by simp[T3,hab,hk.2.1])) (Or.inr (by simp[T3]))
    · exact hmk T4 (fun z hz=>by simp[C,T4] at hz ⊢;rcases hz with rfl | rfl <;> simp) (Or.inr (by simp[T4,hab.symm,hk.2.2.2])) (Or.inr (by simp[T4]))
    · exact hmk E12 (fun z hz=>by simp[C,E12] at hz ⊢;rw[hz];simp) (Or.inl (by simp[E12,hk.1])) (Or.inl (by simp[E12]))
    · exact hmk E23 (fun z hz=>by simp[C,E23] at hz ⊢;rcases hz with rfl | rfl | rfl <;> simp) (Or.inl (by simp[E23,hab,hk.1,hk.2.1])) (Or.inl (by simp[E23]))
    · exact hmk E34 (fun z hz=>by simp[C,E34] at hz ⊢;rw[hz];simp) (Or.inl (by simp[E34,hk.2.1])) (Or.inr (by simp[E34]))
    · exact hmk E41 (fun z hz=>by simp[C,E41] at hz ⊢;rcases hz with rfl | rfl | rfl <;> simp) (Or.inr (by simp[E41,hab.symm,hk.2.2.1,hk.2.2.2])) (Or.inl (by simp[E41]))
 have haf:∀ {S1 S2:Finset (ZMod N)} {x:ZMod N},x∈S1→ x∉S2→ S1≠ S2:=fun h1 h2 h=>h2 (h ▸ h1)
 have hag: ∑ T∈V,w T=w T0+(w T1+w T2+w T3+w T4)+(w E12+w E23+w E34+w E41):=by
  have hVeq:V={T0,T1,T2,T3,T4,E12,E23,E34,E41}:=Finset.ext hac;rw[hVeq]
  have ha_n:a∉({c,d}:Finset (ZMod N)):=by simp[hk.1,hk.2.1]
  have hb_n:b∉({c,d}:Finset (ZMod N)):=by simp[hk.2.2.1,hk.2.2.2]
  have h0n:T0∉({T1,T2,T3,T4,E12,E23,E34,E41}:Finset (Finset (ZMod N))):=by
   simp only[mem_insert,mem_singleton,not_or]
   exact ⟨haf (x:=d) (by simp[T0]) (by simp[T1,hk.2.1.symm,hcd.symm]),
    haf (x:=d) (by simp[T0]) (by simp[T2,hk.2.2.2.symm,hcd.symm]),
    haf (x:=c) (by simp[T0]) (by simp[T3,hk.2.2.1.symm,hcd]),
    haf (x:=c) (by simp[T0]) (by simp[T4,hk.1.symm,hcd]),
    haf (x:=d) (by simp[T0]) (by simp[E12,hcd.symm]),
    haf (x:=b) (by simp[E23]) (by simp[T0,hk.2.2.1,hk.2.2.2]) ∘ Eq.symm,
    haf (x:=c) (by simp[T0]) (by simp[E34,hcd]),
    haf (x:=a) (by simp[E41]) (by simp[T0,hk.1,hk.2.1]) ∘ Eq.symm⟩
  have h1n:T1∉({T2,T3,T4,E12,E23,E34,E41}:Finset (Finset (ZMod N))):=by
   simp only[mem_insert,mem_singleton,not_or]
   exact ⟨haf (x:=a) (by simp[T1]) (by simp[T2,hab,hk.1]),
    haf (x:=a) (by simp[T1]) (by simp[T3,hab,hk.2.1]),
    haf (x:=c) (by simp[T1]) (by simp[T4,hk.1.symm,hcd]),
    haf (x:=a) (by simp[T1]) (by simp[E12,hk.1]),
    haf (x:=a) (by simp[T1]) (by simp[E23,hab,hk.1,hk.2.1]),
    haf (x:=a) (by simp[T1]) (by simp[E34,hk.2.1]),
    haf (x:=d) (by simp[E41]) (by simp[T1,hk.2.1.symm,hcd.symm]) ∘ Eq.symm⟩
  have h2n:T2∉({T3,T4,E12,E23,E34,E41}:Finset (Finset (ZMod N))):=by
   simp only[mem_insert,mem_singleton,not_or]
   exact ⟨haf (x:=c) (by simp[T2]) (by simp[T3,hk.2.2.1.symm,hcd]),
    haf (x:=b) (by simp[T2]) (by simp[T4,hab.symm,hk.2.2.2]),
    haf (x:=b) (by simp[T2]) (by simp[E12,hk.2.2.1]),
    haf (x:=d) (by simp[E23]) (by simp[T2,hk.2.2.2.symm,hcd.symm]) ∘ Eq.symm,
    haf (x:=b) (by simp[T2]) (by simp[E34,hk.2.2.2]),
    haf (x:=b) (by simp[T2]) (by simp[E41,hab.symm,hk.2.2.1,hk.2.2.2])⟩
  have h3n:T3∉({T4,E12,E23,E34,E41}:Finset (Finset (ZMod N))):=by
   simp only[mem_insert,mem_singleton,not_or]
   exact ⟨haf (x:=b) (by simp[T3]) (by simp[T4,hab.symm,hk.2.2.2]),
    haf (x:=b) (by simp[T3]) (by simp[E12,hk.2.2.1]),
    haf (x:=c) (by simp[E23]) (by simp[T3,hk.2.2.1.symm,hcd]) ∘ Eq.symm,
    haf (x:=b) (by simp[T3]) (by simp[E34,hk.2.2.2]),
    haf (x:=b) (by simp[T3]) (by simp[E41,hab.symm,hk.2.2.1,hk.2.2.2])⟩
  have h4n:T4∉({E12,E23,E34,E41}:Finset (Finset (ZMod N))):=by
   simp only[mem_insert,mem_singleton,not_or]
   exact ⟨haf (x:=a) (by simp[T4]) (by simp[E12,hk.1]),
    haf (x:=a) (by simp[T4]) (by simp[E23,hab,hk.1,hk.2.1]),
    haf (x:=a) (by simp[T4]) (by simp[E34,hk.2.1]),
    haf (x:=c) (by simp[E41]) (by simp[T4,hk.1.symm,hcd]) ∘ Eq.symm⟩
  have h5n:E12∉({E23,E34,E41}:Finset (Finset (ZMod N))):=by
   simp only[mem_insert,mem_singleton,not_or]
   exact ⟨haf (x:=d) (by simp[E23]) (by simp[E12,hcd.symm]) ∘ Eq.symm,
    haf (x:=c) (by simp[E12]) (by simp[E34,hcd]),
    haf (x:=d) (by simp[E41]) (by simp[E12,hcd.symm]) ∘ Eq.symm⟩
  have h6n:E23∉({E34,E41}:Finset (Finset (ZMod N))):=by
   simp only[mem_insert,mem_singleton,not_or]
   exact ⟨haf (x:=c) (by simp[E23]) (by simp[E34,hcd]),
    haf (x:=b) (by simp[E23]) (by simp[E41,hab.symm,hk.2.2.1,hk.2.2.2])⟩
  have h7n:E34≠ E41:=haf (x:=c) (by simp[E41]) (by simp[E34,hcd]) |>.symm
  rw[sum_insert h0n,sum_insert h1n,sum_insert h2n,sum_insert h3n,
   sum_insert h4n,sum_insert h5n,sum_insert h6n,sum_pair h7n]
  ring
 have har:#V=9:=by
  have hv:V={T0,T1,T2,T3,T4,E12,E23,E34,E41}:=Finset.ext hac;rw[hv]
  rw[card_insert_of_notMem (by
   simp only[mem_insert,mem_singleton,not_or]
   exact ⟨haf (x:=d) (by simp[T0]) (by simp[T1,hk.2.1.symm,hcd.symm]),
    haf (x:=d) (by simp[T0]) (by simp[T2,hk.2.2.2.symm,hcd.symm]),
    haf (x:=c) (by simp[T0]) (by simp[T3,hk.2.2.1.symm,hcd]),
    haf (x:=c) (by simp[T0]) (by simp[T4,hk.1.symm,hcd]),
    haf (x:=d) (by simp[T0]) (by simp[E12,hcd.symm]),
    haf (x:=b) (by simp[E23]) (by simp[T0,hk.2.2.1,hk.2.2.2]) ∘ Eq.symm,
    haf (x:=c) (by simp[T0]) (by simp[E34,hcd]),
    haf (x:=a) (by simp[E41]) (by simp[T0,hk.1,hk.2.1]) ∘ Eq.symm⟩),
   card_insert_of_notMem (by
    simp only[mem_insert,mem_singleton,not_or]
    exact ⟨haf (x:=a) (by simp[T1]) (by simp[T2,hab,hk.1]),
     haf (x:=a) (by simp[T1]) (by simp[T3,hab,hk.2.1]),
     haf (x:=c) (by simp[T1]) (by simp[T4,hk.1.symm,hcd]),
     haf (x:=a) (by simp[T1]) (by simp[E12,hk.1]),
     haf (x:=a) (by simp[T1]) (by simp[E23,hab,hk.1,hk.2.1]),
     haf (x:=a) (by simp[T1]) (by simp[E34,hk.2.1]),
     haf (x:=d) (by simp[E41]) (by simp[T1,hk.2.1.symm,hcd.symm]) ∘ Eq.symm⟩),
   card_insert_of_notMem (by
    simp only[mem_insert,mem_singleton,not_or]
    exact ⟨haf (x:=c) (by simp[T2]) (by simp[T3,hk.2.2.1.symm,hcd]),
     haf (x:=b) (by simp[T2]) (by simp[T4,hab.symm,hk.2.2.2]),
     haf (x:=b) (by simp[T2]) (by simp[E12,hk.2.2.1]),
     haf (x:=d) (by simp[E23]) (by simp[T2,hk.2.2.2.symm,hcd.symm]) ∘ Eq.symm,
     haf (x:=b) (by simp[T2]) (by simp[E34,hk.2.2.2]),
     haf (x:=b) (by simp[T2]) (by simp[E41,hab.symm,hk.2.2.1,hk.2.2.2])⟩),
   card_insert_of_notMem (by
    simp only[mem_insert,mem_singleton,not_or]
    exact ⟨haf (x:=b) (by simp[T3]) (by simp[T4,hab.symm,hk.2.2.2]),
     haf (x:=b) (by simp[T3]) (by simp[E12,hk.2.2.1]),
     haf (x:=c) (by simp[E23]) (by simp[T3,hk.2.2.1.symm,hcd]) ∘ Eq.symm,
     haf (x:=b) (by simp[T3]) (by simp[E34,hk.2.2.2]),
     haf (x:=b) (by simp[T3]) (by simp[E41,hab.symm,hk.2.2.1,hk.2.2.2])⟩),
   card_insert_of_notMem (by
    simp only[mem_insert,mem_singleton,not_or]
    exact ⟨haf (x:=a) (by simp[T4]) (by simp[E12,hk.1]),
     haf (x:=a) (by simp[T4]) (by simp[E23,hab,hk.1,hk.2.1]),
     haf (x:=a) (by simp[T4]) (by simp[E34,hk.2.1]),
     haf (x:=c) (by simp[E41]) (by simp[T4,hk.1.symm,hcd]) ∘ Eq.symm⟩),
   card_insert_of_notMem (by
    simp only[mem_insert,mem_singleton,not_or]
    exact ⟨haf (x:=d) (by simp[E23]) (by simp[E12,hcd.symm]) ∘ Eq.symm,
     haf (x:=c) (by simp[E12]) (by simp[E34,hcd]),
     haf (x:=d) (by simp[E41]) (by simp[E12,hcd.symm]) ∘ Eq.symm⟩),
   card_insert_of_notMem (by
    simp only[mem_insert,mem_singleton,not_or]
    exact ⟨haf (x:=c) (by simp[E23]) (by simp[E34,hcd]),
     haf (x:=b) (by simp[E23]) (by simp[E41,hab.symm,hk.2.2.1,hk.2.2.2])⟩),
   Finset.card_pair (haf (x:=c) (by simp[E41]) (by simp[E34,hcd]) |>.symm)]
 have has:∀ T∈V,Set.InjOn (fun r:SRow (ZMod N)=>(r.1\C,r.2\C)) (comp T:Set (SRow (ZMod N))):=by
  intro T _ r1 h1 r2 h2 heq;have hf1:=mem_filter.mp h1;have hf2:=mem_filter.mp h2
  by_contra hne
  rcases (hcross r1 (mem_sdiff.mp hf1.1).1 r2 (mem_sdiff.mp hf2.1).1 hne).1 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;by_cases hxC:x∈C
  · exact disjoint_left.mp hf2.2.2 hx2 (hf1.2.1 (mem_inter.mpr ⟨hx1,hxC⟩))
  · have hf:r1.1\C=r2.1\C:=congrArg Prod.fst heq
    have:x∈r2.1\C:=by rw[← hf];exact mem_sdiff.mpr ⟨hx1,hxC⟩
    exact disjoint_left.mp (hsub r2 (mem_sdiff.mp hf2.1).1).2.2 (mem_sdiff.mp this).1 hx2
 have hav:∀ r∈F\R2,#r.1=#r.2∧3≤#r.1:=fun r hr=>by
  have ⟨hrF,hnr⟩:=mem_sdiff.mp hr;have h2:=hbal r hrF;have haw:#r.1≠2:=fun h=>hnr (mem_filter.mpr ⟨hrF,h⟩)
  exact ⟨h2.1,by omega⟩
 have hax:∀ r∈F\R2,(r.1∩{c,d}).Nonempty∧(r.2∩{a,b}).Nonempty:=fun r hr=>by
  have ⟨hrF,hnr⟩:=mem_sdiff.mp hr;have hne:r≠ r0:=fun h=>hnr (h ▸ f);have ⟨hc1,hc2⟩:=hcross r hrF r0 j hne;rw[h2_eq] at hc1;rw[h1_eq,inter_comm] at hc2;exact ⟨hc1,hc2⟩
 have haz:∀ T∈V,∀ r∈comp T,
  (#(r.1\C)+#(r.2\C)=#r.1+#r.2 - (#(r.1∩C)+#(r.2∩C)))∧
  #(r.1∩C)≤#T∧#(r.2∩C)≤4 - #T∧
  (∀ z∈r.1\C,z∉C)∧(∀ z∈r.2\C,z∉C):=fun T hTV r hr=>by
  have hf:=mem_filter.mp hr;have hrF:=(mem_sdiff.mp hf.1).1;have hTC:=mem_powerset.mp (mem_filter.mp hTV).1;have hc1:=Finset.card_sdiff_add_card_inter r.1 C;have hc2:=Finset.card_sdiff_add_card_inter r.2 C;have hbe:r.2∩C⊆C\T:=fun z hz=>mem_sdiff.mpr
   ⟨(mem_inter.mp hz).2,fun hT=>disjoint_left.mp hf.2.2 (mem_inter.mp hz).1 hT⟩
  have hsT:=card_sdiff_add_card_eq_card hTC
  exact ⟨by omega,card_le_card hf.2.1,(card_le_card hbe).trans (by omega),
   fun z hz=>(mem_sdiff.mp hz).2,fun z hz=>(mem_sdiff.mp hz).2⟩
 have hbf:∀ T∈V,∀ r∈comp T,4≤#r.1→
  4≤#(r.1\C)+#(r.2\C)∧
  (#T=2→2≤#(r.1\C)∧2≤#(r.2\C))∧
  ((#T=1∨#T=3)→(1≤#(r.1\C)∧3≤#(r.2\C))∨(3≤#(r.1\C)∧1≤#(r.2\C))):=by
  intro T hTV r hr h4;have hsz:=haz T hTV r hr;have heq:=(hav r (mem_filter.mp hr).1).1;have hc1:=Finset.card_sdiff_add_card_inter r.1 C;have hc2:=Finset.card_sdiff_add_card_inter r.2 C
  exact ⟨by omega,fun hT2=>⟨by omega,by omega⟩,fun h13=>by rcases h13 with h1 | h3;exact Or.inr ⟨by omega,by omega⟩;exact Or.inl ⟨by omega,by omega⟩⟩
 have hbj:∀ T∈V,∀ r∈comp T,2≤#(r.1\C)+#(r.2\C)∧
  (#(r.1\C)+#(r.2\C)=2→#r.1=3∧#(r.1∩C)+#(r.2∩C)=4):=by
  intro T hTV r hr;have hsz:=haz T hTV r hr;have h3:=hav r (mem_filter.mp hr).1
  have h4:#(r.1∩C)+#(r.2∩C)≤4:=by
   have hd:=Disjoint.mono (inter_subset_left (s₁:=r.1) (s₂:=C)) (inter_subset_left (s₁:=r.2) (s₂:=C)) (hsub r (mem_sdiff.mp (mem_filter.mp hr).1).1).2.2;rw[← card_union_of_disjoint hd];exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hh.le
  exact ⟨by omega,fun h2=>⟨by omega,by omega⟩⟩
 let R3:=(F\R2).filter fun r=>#r.1=3
 let mkA (y x:ZMod N):=R3.filter fun r=>r.1∩C={y}∧r.2∩C={x}
 let A1:=mkA c b;let A2:=mkA c a;let A3:=mkA d a;let A4:=mkA d b
 let a1:=#A1;let a2:=#A2;let a3:=#A3;let a4:=#A4
 let mkB (T:Finset (ZMod N)):=(comp T).filter fun r=>#r.1=3∧#(r.1∩C)+#(r.2∩C)=3
 let t0:=#(mkB T0);let t1:=#(mkB T1);let t2:=#(mkB T2);let t3:=#(mkB T3);let t4:=#(mkB T4)
 let u12:=#(mkB E12);let u23:=#(mkB E23);let u34:=#(mkB E34);let u41:=#(mkB E41)
 let mkC (T:Finset (ZMod N)):=(comp T).filter fun r=>#r.1=3∧#(r.1∩C)=2∧#(r.2∩C)=2
 have hbk:∀ r∈F,∑ z∈r.1\C,z - ∑ z∈r.2\C,z=δ - (∑ z∈r.1∩C,z - ∑ z∈r.2∩C,z):=fun r hr=>by
  have s1:=z3e r.1 C;have s2:=z3e r.2 C
  linear_combination hdisp r hr+s1 - s2
 have hbl:∀ T∈V,∀ r1∈comp T,∀ r2∈comp T,
  #(r1.1\C)=1→#(r1.2\C)=1→#(r2.1\C)=1→#(r2.2\C)=1→
  r1.1\C=r2.2\C→ r1.2\C=r2.1\C→ False:=by
  intro T hTV r1 hr1 r2 hr2 p1 q1 p2 q2 e1 e2
  have h1:=(hbj T hTV r1 hr1).2 (by omega)
  have h2:=(hbj T hTV r2 hr2).2 (by omega)
  have h1C:r1.1∩C=T∧r1.2∩C=C\T:=by
   have sz:=haz T hTV r1 hr1;have hTC:=mem_powerset.mp (mem_filter.mp hTV).1;have hf1:=mem_filter.mp hr1;have hbe:r1.2∩C⊆C\T:=fun z hz=>mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun hT=>disjoint_left.mp hf1.2.2 (mem_inter.mp hz).1 hT⟩;have hTs:=card_sdiff_add_card_eq_card hTC
   exact ⟨eq_of_subset_of_card_le hf1.2.1 (by omega),eq_of_subset_of_card_le hbe (by omega)⟩
  have h2C:r2.1∩C=T∧r2.2∩C=C\T:=by
   have sz:=haz T hTV r2 hr2;have hTC:=mem_powerset.mp (mem_filter.mp hTV).1;have hf2:=mem_filter.mp hr2;have hbe:r2.2∩C⊆C\T:=fun z hz=>mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun hT=>disjoint_left.mp hf2.2.2 (mem_inter.mp hz).1 hT⟩;have hTs:=card_sdiff_add_card_eq_card hTC
   exact ⟨eq_of_subset_of_card_le hf2.2.1 (by omega),eq_of_subset_of_card_le hbe (by omega)⟩
  have hd1:=hbk r1 (mem_sdiff.mp (mem_filter.mp hr1).1).1;have hd2:=hbk r2 (mem_sdiff.mp (mem_filter.mp hr2).1).1;rw[h1C.1,h1C.2] at hd1;rw[h2C.1,h2C.2] at hd2
  have hbr: ∑ z∈r1.1\C,z - ∑ z∈r1.2\C,z=-(∑ z∈r1.1\C,z - ∑ z∈r1.2\C,z):=by
   have hsw: ∑ z∈r2.1\C,z - ∑ z∈r2.2\C,z=-(∑ z∈r1.1\C,z - ∑ z∈r1.2\C,z):=by
    rw[← e2,e1];ring
   linear_combination hd1 - hd2+hsw
  rcases card_eq_one.mp p1 with ⟨x,hx⟩;rcases card_eq_one.mp q1 with ⟨y,hy⟩;rw[hx,hy,sum_singleton,sum_singleton] at hbr;have hxE:=(hsub r1 (mem_sdiff.mp (mem_filter.mp hr1).1).1).1 (mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1;have hyE:=(hsub r1 (mem_sdiff.mp (mem_filter.mp hr1).1).1).2.1 (mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).1
  have h2xy:2*x=2*y:=by linear_combination hbr
  have hxy:=hinj (hEA hxE) (hEA hyE) h2xy;exact disjoint_left.mp (hsub r1 (mem_sdiff.mp (mem_filter.mp hr1).1).1).2.2
   (mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1 (hxy ▸ (mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).1)
 have hbx:∀ (y x:ZMod N),y∈({c,d}:Finset (ZMod N))→ x∈({a,b}:Finset (ZMod N))→#(mkA y x)≤3:=by
  intro y x hy hx
  let G:=(mkA y x).image fun r=>(r.1\C,r.2\C)
  have hAG:∀ r∈mkA y x,r∈F∧#r.1=3∧#r.2=3∧r.1∩C={y}∧r.2∩C={x}:=fun r hr=>by
   have hf:=mem_filter.mp hr;have hf3:=mem_filter.mp hf.1;have hrF:=(mem_sdiff.mp hf3.1).1;exact ⟨hrF,hf3.2,(hbal r hrF).1.symm.trans hf3.2,hf.2.1,hf.2.2⟩
  have hyC:y∈C:=by simp only[mem_insert,mem_singleton] at hy;rcases hy with rfl | rfl <;> simp[C]
  have hxC:x∈C:=by simp only[mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl <;> simp[C]
  have hcc:Set.InjOn (fun r:SRow (ZMod N)=>(r.1\C,r.2\C)) (mkA y x:Set (SRow (ZMod N))):=by
   intro r1 h1 r2 h2 heq;have m1:=hAG r1 h1;have m2:=hAG r2 h2;have hf:r1.1\C=r2.1\C:=congrArg Prod.fst heq;have hs:r1.2\C=r2.2\C:=congrArg Prod.snd heq;exact Prod.ext
    (by rw[← Finset.sdiff_union_inter r1.1 C,← Finset.sdiff_union_inter r2.1 C,hf,m1.2.2.2.1,m2.2.2.2.1])
    (by rw[← Finset.sdiff_union_inter r1.2 C,← Finset.sdiff_union_inter r2.2 C,hs,m1.2.2.2.2,m2.2.2.2.2])
  have hce:∀ g∈G,#g.1=2∧#g.2=2:=by
   intro g hg;rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have m:=hAG r hr;have hc1:=Finset.card_sdiff_add_card_inter r.1 C;have hc2:=Finset.card_sdiff_add_card_inter r.2 C;rw[m.2.2.2.1,card_singleton] at hc1;rw[m.2.2.2.2,card_singleton] at hc2
   exact ⟨by dsimp only;omega,by dsimp only;omega⟩
  have hcf:z13 A (E\C) 0 (δ - (y - x)) G:=fun g hg=>by
   rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have m:=hAG r hr;have hsz:=hce _ hg;refine ⟨Finset.sdiff_subset_sdiff (hsub r m.1).1 (Finset.Subset.refl _),
    Finset.sdiff_subset_sdiff (hsub r m.1).2.1 (Finset.Subset.refl _),
    Disjoint.mono sdiff_subset sdiff_subset (hsub r m.1).2.2,
    Or.inl (card_pos.mp (by omega)),by omega,?_⟩
   have hd:=hbk r m.1;rw[m.2.2.2.1,m.2.2.2.2,sum_singleton,sum_singleton] at hd;exact hd
  have hcrA:z4 G:=fun g1 hg1 g2 hg2 hne=>by
   rcases mem_image.mp hg1 with ⟨r1,h1,rfl⟩;rcases mem_image.mp hg2 with ⟨r2,h2,rfl⟩;have m1:=hAG r1 h1;have m2:=hAG r2 h2
   have hcg:r1≠ r2:=fun h=>hne (by subst h;rfl)
   have ⟨hc1,hc2⟩:=hcross r1 m1.1 r2 m2.1 hcg
   have hch:∀ (u v:SRow (ZMod N)),u.1∩C={y}→ v.2∩C={x}→(u.1∩v.2).Nonempty→((u.1\C)∩(v.2\C)).Nonempty:=by
    intro u v hu hv ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;refine ⟨z,mem_inter.mpr ⟨mem_sdiff.mpr ⟨z1,fun hzC=>?_⟩,mem_sdiff.mpr ⟨z2,fun hzC=>?_⟩⟩⟩
    · have e1:z=y:=mem_singleton.mp (hu ▸ mem_inter.mpr ⟨z1,hzC⟩)
      have e2:z=x:=mem_singleton.mp (hv ▸ mem_inter.mpr ⟨z2,hzC⟩);simp only[mem_insert,mem_singleton] at hy hx;rcases hy with rfl | rfl <;> rcases hx with rfl | rfl
      · exact hk.1 (e2.symm.trans e1)
      · exact hk.2.2.1 (e2.symm.trans e1)
      · exact hk.2.1 (e2.symm.trans e1)
      · exact hk.2.2.2 (e2.symm.trans e1)
    · have e1:z=y:=mem_singleton.mp (hu ▸ mem_inter.mpr ⟨z1,hzC⟩)
      have e2:z=x:=mem_singleton.mp (hv ▸ mem_inter.mpr ⟨z2,hzC⟩);simp only[mem_insert,mem_singleton] at hy hx;rcases hy with rfl | rfl <;> rcases hx with rfl | rfl
      · exact hk.1 (e2.symm.trans e1)
      · exact hk.2.2.1 (e2.symm.trans e1)
      · exact hk.2.1 (e2.symm.trans e1)
      · exact hk.2.2.2 (e2.symm.trans e1)
   exact ⟨hch r1 r2 m1.2.2.2.1 m2.2.2.2.2 hc1,hch r2 r1 m2.2.2.2.1 m1.2.2.2.2 hc2⟩
  have:=z17 (sdiff_subset.trans hEA) hA hinj hcf hce
  rw[← card_image_of_injOn hcc];exact this
 have hci:a1≤3:=hbx c b (by simp) (by simp)
 have hcj:a2≤3:=hbx c a (by simp) (by simp)
 have hck:a3≤3:=hbx d a (by simp) (by simp)
 have hcl:a4≤3:=hbx d b (by simp) (by simp)
 have hcm:∀ (y x:ZMod N) (T:Finset (ZMod N)),T∈V→ y∈T→ x∉T→ mkA y x⊆comp T:=by
  intro y x T hTV hy hx r hr;have hTC:=mem_powerset.mp (mem_filter.mp hTV).1;have hf:=mem_filter.mp hr;have hr3:=(mem_filter.mp hf.1).1
  refine mem_filter.mpr ⟨hr3,by rw[hf.2.1,singleton_subset_iff];exact hy,
   disjoint_left.mpr fun z hz1 hz2=>?_⟩
  have:z=x:=mem_singleton.mp (hf.2.2 ▸ mem_inter.mpr ⟨hz1,hTC hz2⟩)
  exact hx (this ▸ hz2)
 have hco:∀ (y1 x1 y2 x2:ZMod N),(y1≠ y2∨x1≠ x2)→ Disjoint (mkA y1 x1) (mkA y2 x2):=by
  intro y1 x1 y2 x2 hne;refine disjoint_left.mpr fun r h1 h2=>?_;have f1:=(mem_filter.mp h1).2;have f2:=(mem_filter.mp h2).2;rcases hne with hy | hx
  · exact hy (Finset.singleton_injective (f1.1.symm.trans f2.1))
  · exact hx (Finset.singleton_injective (f1.2.symm.trans f2.2))
 have hcp:a1+a2+a3+a4≤6:=by
  let Aall:=A1∪A2∪A3∪A4
  have hcq:T0∈V:=(hac T0).mpr (by simp)
  have hcs:Aall⊆comp T0:=union_subset (union_subset (union_subset
   (hcm c b T0 hcq (by simp[T0]) (by simp[T0,hk.2.2.1,hk.2.2.2]))
   (hcm c a T0 hcq (by simp[T0]) (by simp[T0,hk.1,hk.2.1])))
   (hcm d a T0 hcq (by simp[T0]) (by simp[T0,hk.1,hk.2.1])))
   (hcm d b T0 hcq (by simp[T0]) (by simp[T0,hk.2.2.1,hk.2.2.2]))
  have hct:=perm_cost_le_one (F:=Aall.image fun r=>(r.1\C,r.2\C))
   (fun s hs=>by rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact (hn.1 T0 hcq).1 _ (Finset.mem_image_of_mem _ (hcs hr)))
   (fun s1 h1 s2 h2 hne=>by
    rcases mem_image.mp h1 with ⟨r1,hr1,rfl⟩;rcases mem_image.mp h2 with ⟨r2,hr2,rfl⟩;exact (hn.1 T0 hcq).2 _ (Finset.mem_image_of_mem _ (hcs hr1)) _ (Finset.mem_image_of_mem _ (hcs hr2)) hne)
  have hcu: ∑ s∈Aall.image (fun r=>(r.1\C,r.2\C)),z6 s=(#Aall:ℚ) / 6:=by
   rw[sum_image (Set.InjOn.mono hcs (has T0 hcq))]
   have:∀ r∈Aall,z6 (r.1\C,r.2\C)=1 / 6:=fun r hr=>by
    have hcv:r∈A1∨r∈A2∨r∈A3∨r∈A4:=by simp only[Aall,mem_union] at hr;tauto
    have h11:#(r.1∩C)=1∧#(r.2∩C)=1∧#r.1=3:=by
     rcases hcv with h | h | h | h <;> (have hf:=mem_filter.mp h;exact ⟨by rw[hf.2.1,card_singleton],by rw[hf.2.2,card_singleton],(mem_filter.mp hf.1).2⟩)
    have hq3:#r.2=3:=(hbal r (mem_sdiff.mp (mem_filter.mp (by rcases hcv with h | h | h | h <;> exact (mem_filter.mp h).1)).1).1).1.symm.trans h11.2.2
    have hc1:=Finset.card_sdiff_add_card_inter r.1 C;have hc2:=Finset.card_sdiff_add_card_inter r.2 C;unfold z6;dsimp only
    rw[show #(r.1\C)=2 by omega,show #(r.2\C)=2 by omega];norm_num [Nat.choose]
   rw[sum_congr rfl this,sum_const,nsmul_eq_mul];ring
  have hcard_A:#Aall=a1+a2+a3+a4:=by
   rw[card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hco c b d b (Or.inl hcd),hco c a d b (Or.inl hcd)⟩,hco d a d b (Or.inr hab)⟩),
    card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hco c b d a (Or.inl hcd),hco c a d a (Or.inl hcd)⟩),
    card_union_of_disjoint (hco c b c a (Or.inr hab.symm))]
  rw[hcu] at hct
  have:(#Aall:ℚ)≤6:=by linarith
  have:#Aall≤6:=by exact_mod_cast this
  omega
 have hcy:u12+u23+u34+u41=t0+t1+t2+t3+t4:=by
  let Ball:=(F\R2).filter fun r=>#r.1=3∧#(r.1∩C)+#(r.2∩C)=3
  have hcz:∀ T∈V,mkB T=Ball.filter fun r=>r.1∩C⊆T∧Disjoint r.2 T:=by
   intro T _;ext r;simp only[mkB,comp,Ball,mem_filter];tauto
  have hdc:∀ (L:Finset (Finset (ZMod N))),(∀ T∈L,T∈V)→
   ∑ T∈L,#(mkB T)= ∑ r∈Ball,(L.filter fun T=>r.1∩C⊆T∧Disjoint r.2 T).card:=by
   intro L hLV
   have h1:∀ T∈L,#(mkB T)= ∑ r∈Ball,if r.1∩C⊆T∧Disjoint r.2 T then 1 else 0:=fun T hT=>by
    rw[hcz T (hLV T hT),card_filter]
   rw[sum_congr rfl h1,sum_comm];exact sum_congr rfl fun r _ => (card_filter _ _).symm
  let Ledge:Finset (Finset (ZMod N)):={E12,E23,E34,E41}
  let Lvert:Finset (Finset (ZMod N)):={T0,T1,T2,T3,T4}
  have hdd:∀ T∈Ledge,T∈V:=fun T hT=>by
   simp only[Ledge,mem_insert,mem_singleton] at hT;refine (hac T).mpr ?_;rcases hT with rfl | rfl | rfl | rfl <;> simp
  have hde:∀ T∈Lvert,T∈V:=fun T hT=>by
   simp only[Lvert,mem_insert,mem_singleton] at hT;refine (hac T).mpr ?_;rcases hT with rfl | rfl | rfl | rfl | rfl <;> simp
  have hsum_L: ∑ r∈Ball,(Ledge.filter fun T=>r.1∩C⊆T∧Disjoint r.2 T).card=
   ∑ r∈Ball,(Lvert.filter fun T=>r.1∩C⊆T∧Disjoint r.2 T).card:=by
   refine sum_congr rfl fun r hr=>?_;have hf:=mem_filter.mp hr;have hr3:=hf.1;have h3:=hf.2.2;have hdf:∀ T:Finset (ZMod N),T⊆C→(r.1∩C⊆T∧Disjoint r.2 T↔r.1∩C⊆T∧Disjoint (r.2∩C) T):=fun T hTC=>
    ⟨fun ⟨h1,h2⟩=>⟨h1,Disjoint.mono inter_subset_left (Finset.Subset.refl _) h2⟩,
     fun ⟨h1,h2⟩=>⟨h1,disjoint_left.mpr fun z hz1 hz2=>disjoint_left.mp h2 (mem_inter.mpr ⟨hz1,hTC hz2⟩) hz2⟩⟩
   have hcr:=hax r hr3
   have hdh:1≤#(r.1∩C):=by
    rcases hcr.1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz
    exact card_pos.mpr ⟨z,mem_inter.mpr ⟨z1,by simp[C] at z2 ⊢;tauto⟩⟩
   have hdi:1≤#(r.2∩C):=by
    rcases hcr.2 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz
    exact card_pos.mpr ⟨z,mem_inter.mpr ⟨z1,by simp[C] at z2 ⊢;tauto⟩⟩
   have hd_r:Disjoint (r.1∩C) (r.2∩C):=Disjoint.mono inter_subset_left inter_subset_left (hsub r (mem_sdiff.mp hr3).1).2.2
   have hdl:(#(r.1∩C)=1∧#(r.2∩C)=2)∨(#(r.1∩C)=2∧#(r.2∩C)=1):=by omega
   have hpr:=z4f hab hcd hk hd_r inter_subset_right inter_subset_right
    (by rcases hcr.1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;simp only[mem_insert,mem_singleton] at z2;exact ⟨z,mem_inter.mpr ⟨mem_inter.mpr ⟨z1,by rcases z2 with rfl | rfl <;> simp[C]⟩,by simp[z2]⟩⟩)
    (by rcases hcr.2 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;simp only[mem_insert,mem_singleton] at z2;exact ⟨z,mem_inter.mpr ⟨mem_inter.mpr ⟨z1,by rcases z2 with rfl | rfl <;> simp[C]⟩,by simp[z2]⟩⟩)
    hdl
   have he1:(Ledge.filter fun T=>r.1∩C⊆T∧Disjoint r.2 T)=(Ledge.filter fun T=>r.1∩C⊆T∧Disjoint (r.2∩C) T):=
    filter_congr fun T hT=>hdf T (mem_powerset.mp (mem_filter.mp (hdd T hT)).1)
   have he2:(Lvert.filter fun T=>r.1∩C⊆T∧Disjoint r.2 T)=(Lvert.filter fun T=>r.1∩C⊆T∧Disjoint (r.2∩C) T):=
    filter_congr fun T hT=>hdf T (mem_powerset.mp (mem_filter.mp (hde T hT)).1)
   rw[he1,he2,hpr.1,hpr.2]
  have hL_sum:=hdc Ledge hdd;have hV_sum':=hdc Lvert hde
  have hLe_eq: ∑ T∈Ledge,#(mkB T)=u12+u23+u34+u41:=by
   rw[show Ledge={E12,E23,E34,E41} from rfl]
   rw[sum_insert (by simp only[mem_insert,mem_singleton,not_or];exact ⟨haf (x:=d) (by simp[E23]) (by simp[E12,hcd.symm]) ∘ Eq.symm,haf (x:=c) (by simp[E12]) (by simp[E34,hcd]),haf (x:=d) (by simp[E41]) (by simp[E12,hcd.symm]) ∘ Eq.symm⟩),
    sum_insert (by simp only[mem_insert,mem_singleton,not_or];exact ⟨haf (x:=c) (by simp[E23]) (by simp[E34,hcd]),haf (x:=b) (by simp[E23]) (by simp[E41,hab.symm,hk.2.2.1,hk.2.2.2])⟩),
    sum_pair (haf (x:=c) (by simp[E41]) (by simp[E34,hcd]) |>.symm)]
   ring
  have hLv_eq: ∑ T∈Lvert,#(mkB T)=t0+t1+t2+t3+t4:=by
   rw[show Lvert={T0,T1,T2,T3,T4} from rfl]
   rw[sum_insert (by simp only[mem_insert,mem_singleton,not_or];exact ⟨haf (x:=d) (by simp[T0]) (by simp[T1,hk.2.1.symm,hcd.symm]),haf (x:=d) (by simp[T0]) (by simp[T2,hk.2.2.2.symm,hcd.symm]),haf (x:=c) (by simp[T0]) (by simp[T3,hk.2.2.1.symm,hcd]),haf (x:=c) (by simp[T0]) (by simp[T4,hk.1.symm,hcd])⟩),
    sum_insert (by simp only[mem_insert,mem_singleton,not_or];exact ⟨haf (x:=a) (by simp[T1]) (by simp[T2,hab,hk.1]),haf (x:=a) (by simp[T1]) (by simp[T3,hab,hk.2.1]),haf (x:=c) (by simp[T1]) (by simp[T4,hk.1.symm,hcd])⟩),
    sum_insert (by simp only[mem_insert,mem_singleton,not_or];exact ⟨haf (x:=c) (by simp[T2]) (by simp[T3,hk.2.2.1.symm,hcd]),haf (x:=b) (by simp[T2]) (by simp[T4,hab.symm,hk.2.2.2])⟩),
    sum_pair (haf (x:=b) (by simp[T3]) (by simp[T4,hab.symm,hk.2.2.2]))]
   ring
  linarith
 have hdp:∀ T∈V,∀ r∈comp T,#(r.1\C)+#(r.2\C)=3↔r∈mkB T:=fun T hTV r hr=>by
  have hsz:=haz T hTV r hr;have h3:=hav r (mem_filter.mp hr).1
  have h4:#(r.1∩C)+#(r.2∩C)≤4:=by
   have hd:=Disjoint.mono (inter_subset_left (s₁:=r.1) (s₂:=C)) (inter_subset_left (s₁:=r.2) (s₂:=C)) (hsub r (mem_sdiff.mp (mem_filter.mp hr).1).1).2.2;rw[← card_union_of_disjoint hd];exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hh.le
  simp only[mkB,mem_filter,hr,true_and];omega
 have hdq:∀ T∈V,∀ r∈comp T,#(r.1\C)+#(r.2\C)=2↔r∈mkC T∨(#r.1=3∧#(r.1∩C)+#(r.2∩C)=4∧(#(r.1∩C)=1∨#(r.2∩C)=1)):=by
  intro T hTV r hr;have hsz:=haz T hTV r hr;have h3:=hav r (mem_filter.mp hr).1;have hcr:=hax r (mem_filter.mp hr).1
  have hdh:1≤#(r.1∩C):=by
   rcases hcr.1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz
   exact card_pos.mpr ⟨z,mem_inter.mpr ⟨z1,by simp only[mem_insert,mem_singleton] at z2;rcases z2 with rfl | rfl <;> simp[C]⟩⟩
  have hdi:1≤#(r.2∩C):=by
   rcases hcr.2 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz
   exact card_pos.mpr ⟨z,mem_inter.mpr ⟨z1,by simp only[mem_insert,mem_singleton] at z2;rcases z2 with rfl | rfl <;> simp[C]⟩⟩
  simp only[mkC,mem_filter,hr,true_and];constructor
  · intro h2;have hr3:#r.1=3:=by omega
    have h4:#(r.1∩C)+#(r.2∩C)=4:=by omega
    by_cases h22:#(r.1∩C)=2
    · exact Or.inl ⟨hr3,h22,by omega⟩
    · exact Or.inr ⟨hr3,h4,by omega⟩
  · rintro (⟨h1,h2,h3' ⟩ | ⟨h1,h2,_⟩) <;> omega
 have hdr:∀ T∈V,
  (∃ r1∈mkB T,#(r1.1\C)=2∧#(r1.2\C)=1)→
  (∃ r2∈mkB T,#(r2.1\C)=1∧#(r2.2\C)=2)→
  #(mkB T)=2∧μ T=1 / 4∧w T=-2:=by
  intro T hTV ⟨r1,h1,h1p,h1q⟩ ⟨r2,h2,h2p,h2q⟩;have hc1:=(mem_filter.mp h1).1;have hc2:=(mem_filter.mp h2).1
  have hds:r1≠ r2:=fun h=>by subst h;omega
  have hcr:=(hn.1 T hTV).2;have h1r:=Finset.mem_image_of_mem (fun r:SRow (ZMod N)=>(r.1\C,r.2\C)) hc1;have h2r:=Finset.mem_image_of_mem (fun r:SRow (ZMod N)=>(r.1\C,r.2\C)) hc2;have hcg:(r1.1\C,r1.2\C)≠(r2.1\C,r2.2\C):=fun h=>hds (has T hTV hc1 hc2 h);rcases card_eq_one.mp h1q with ⟨y,hy⟩;rcases card_eq_one.mp h2p with ⟨x,hx⟩
  have hxy:y=x:=by
   rcases (hcr _ h2r _ h1r hcg.symm).1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;dsimp only at z1 z2;rw[hx,mem_singleton] at z1;rw[hy,mem_singleton] at z2;exact z2.symm.trans z1
  have hdv:res T={(r1.1\C,r1.2\C),(r2.1\C,r2.2\C)}:=by
   ext s;constructor
   · intro hs;by_contra hns;simp only[mem_insert,mem_singleton,not_or] at hns;have ⟨z1,hz1⟩:=(hcr s hs _ h1r hns.1).1;have ⟨z2,hz2⟩:=(hcr s hs _ h2r hns.2).2
     have hzy:y∈s.1:=by have ⟨a1,a2⟩:=mem_inter.mp hz1;dsimp only at a2;rw[hy,mem_singleton] at a2;exact a2 ▸ a1
     have hzx:x∈s.2:=by have ⟨a1,a2⟩:=mem_inter.mp hz2;dsimp only at a1;rw[hx,mem_singleton] at a1;exact a1 ▸ a2
     exact disjoint_left.mp ((hn.1 T hTV).1 s hs).2.2 hzy (hxy ▸ hzx)
   · intro hs;simp only[mem_insert,mem_singleton] at hs;exact hs.elim (· ▸ h1r) (· ▸ h2r)
  have hdy:mkB T={r1,r2}:=by
   ext r;constructor
   · intro hr;have hrc:=(mem_filter.mp hr).1;have hm:(r.1\C,r.2\C)∈res T:=Finset.mem_image_of_mem _ hrc;rw[hdv] at hm;simp only[mem_insert,mem_singleton] at hm ⊢;exact hm.elim (fun h=>Or.inl (has T hTV hrc hc1 h)) (fun h=>Or.inr (has T hTV hrc hc2 h))
   · intro hr;simp only[mem_insert,mem_singleton] at hr;exact hr.elim (· ▸ h1) (· ▸ h2)
  have hμ:μ T=1 / 4:=by
   dsimp only[μ];rw[hdv,sum_pair hcg,z3b h1p h1q,z3c h2p h2q];norm_num
  exact ⟨by rw[hdy,Finset.card_pair hds],hμ,by dsimp[w];linarith⟩
 have hea:∀ T∈V,#T=2→∀ s∈res T,s.1.Nonempty∧s.2.Nonempty∧2≤#s.1+#s.2:=by
  intro T hTV hT2 s hs;rcases mem_image.mp hs with ⟨r,hr,rfl⟩;have hsz:=haz T hTV r hr;have h3:=hav r (mem_filter.mp hr).1;have h1s:=Finset.card_sdiff_add_card_inter r.1 C;have h2s:=Finset.card_sdiff_add_card_inter r.2 C
  exact ⟨card_pos.mp (by dsimp only;omega),card_pos.mp (by dsimp only;omega),
   (hbj T hTV r hr).1⟩
 have hed:∀ T∈V,#T=2→#(mkC T)≤1:=by
  intro T hTV hT2;by_contra hgt;have h2c:2≤#(mkC T):=by omega
  rcases Finset.exists_subset_card_eq h2c with ⟨S,hSM,hSc⟩;rcases card_eq_two.mp hSc with ⟨r1,r2,hne,hSeq⟩
  have m1:=mem_filter.mp (hSM (by rw[hSeq];exact Finset.mem_insert_self r1 _))
  have m2:=mem_filter.mp (hSM (by rw[hSeq];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self r2)))
  have hTC:=mem_powerset.mp (mem_filter.mp hTV).1;have hTs:=card_sdiff_add_card_eq_card hTC;have h1C:r1.1∩C=T∧r1.2∩C=C\T:=
   ⟨eq_of_subset_of_card_le (mem_filter.mp m1.1).2.1 (by omega),
    eq_of_subset_of_card_le (fun z hz=>mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun h=>disjoint_left.mp (mem_filter.mp m1.1).2.2 (mem_inter.mp hz).1 h⟩) (by omega)⟩
  have h2C:r2.1∩C=T∧r2.2∩C=C\T:=
   ⟨eq_of_subset_of_card_le (mem_filter.mp m2.1).2.1 (by omega),
    eq_of_subset_of_card_le (fun z hz=>mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun h=>disjoint_left.mp (mem_filter.mp m2.1).2.2 (mem_inter.mp hz).1 h⟩) (by omega)⟩
  have hc1:=Finset.card_sdiff_add_card_inter r1.1 C;have hc2:=Finset.card_sdiff_add_card_inter r1.2 C;have hc3:=Finset.card_sdiff_add_card_inter r2.1 C;have hc4:=Finset.card_sdiff_add_card_inter r2.2 C;have he1:=(hav r1 (mem_filter.mp m1.1).1).1;have he2:=(hav r2 (mem_filter.mp m2.1).1).1
  rcases card_eq_one.mp (show #(r1.1\C)=1 by omega) with ⟨x1,hx1⟩
  rcases card_eq_one.mp (show #(r1.2\C)=1 by omega) with ⟨y1,hy1⟩
  rcases card_eq_one.mp (show #(r2.1\C)=1 by omega) with ⟨x2,hx2⟩
  rcases card_eq_one.mp (show #(r2.2\C)=1 by omega) with ⟨y2,hy2⟩;have hd1:=hbk r1 (mem_sdiff.mp (mem_filter.mp m1.1).1).1;have hd2:=hbk r2 (mem_sdiff.mp (mem_filter.mp m2.1).1).1;rw[h1C.1,h1C.2,hx1,hy1,sum_singleton,sum_singleton] at hd1;rw[h2C.1,h2C.2,hx2,hy2,sum_singleton,sum_singleton] at hd2;have heh:x1 - y1=x2 - y2:=hd1.trans hd2.symm;have hx1E:=(hsub r1 (mem_sdiff.mp (mem_filter.mp m1.1).1).1).1 (mem_sdiff.mp (hx1 ▸ Finset.mem_singleton_self x1)).1;have hy1E:=(hsub r1 (mem_sdiff.mp (mem_filter.mp m1.1).1).1).2.1 (mem_sdiff.mp (hy1 ▸ Finset.mem_singleton_self y1)).1;have hx2E:=(hsub r2 (mem_sdiff.mp (mem_filter.mp m2.1).1).1).1 (mem_sdiff.mp (hx2 ▸ Finset.mem_singleton_self x2)).1;have hy2E:=(hsub r2 (mem_sdiff.mp (mem_filter.mp m2.1).1).1).2.1 (mem_sdiff.mp (hy2 ▸ Finset.mem_singleton_self y2)).1;have hxy1:x1≠ y1:=fun h=>disjoint_left.mp (hsub r1 (mem_sdiff.mp (mem_filter.mp m1.1).1).1).2.2
   (mem_sdiff.mp (hx1 ▸ Finset.mem_singleton_self x1)).1 (h ▸ (mem_sdiff.mp (hy1 ▸ Finset.mem_singleton_self y1)).1)
  have ⟨ex,ey⟩:=z16 hA hinj (hEA hx1E) (hEA hy1E) (hEA hx2E) (hEA hy2E) hxy1 heh
  exact hne (has T hTV m1.1 m2.1 (Prod.ext (by change r1.1\C=r2.1\C;rw[hx1,hx2,ex]) (by change r1.2\C=r2.2\C;rw[hy1,hy2,ey])))
 have hen:∀ T∈V,#T=2→
  w T≤2∧
  (#(mkC T)=0→#(mkB T)=0→∀ (A_T:Finset (SRow (ZMod N))),A_T⊆comp T→
   (∀ r∈A_T,#(r.1\C)=2∧#(r.2\C)=2)→
   (∀ r∈comp T,#(r.1\C)=2→#(r.2\C)=2→ r∈A_T∨#r.1=4)→
   (∃ δA:ZMod N,∀ r∈A_T,∑ z∈r.1\C,z - ∑ z∈r.2\C,z=δA)→
   w T≤(#A_T:ℚ) / 2)∧
  (#(mkC T)=0→1≤#(mkB T)→#(mkB T)≤2∧w T≤(#(mkB T):ℚ) - 1∧
   (#(mkB T)=2→#((res T).filter fun s=>#s.1=2∧#s.2=2)≤1)∧
   ((∃ r1∈mkB T,#(r1.1\C)=2∧#(r1.2\C)=1)→
    (∃ r2∈mkB T,#(r2.1\C)=1∧#(r2.2\C)=2)→ w T=-2))∧
  (1≤#(mkC T)→#(mkB T)≤1∧(#(mkB T)=1→#((res T).filter fun s=>#s.1=2∧#s.2=2)=0)∧
   (#(mkB T)=0→∀ (A_T:Finset (SRow (ZMod N))),A_T⊆comp T→
   (∀ r∈A_T,#(r.1\C)=2∧#(r.2\C)=2)→
   (∀ r∈comp T,#(r.1\C)=2→#(r.2\C)=2→ r∈A_T∨#r.1=4)→
   (∃ δA:ZMod N,∀ r∈A_T,∑ z∈r.1\C,z - ∑ z∈r.2\C,z=δA)→
   #A_T≤1∧(#A_T=0→ w T≤1))):=by
  intro T hTV hT2
  have heo:∀ s1∈res T,∀ s2∈res T,#s1.1=1→#s1.2=1→#s2.1=1→#s2.2=1→ s1.1=s2.2→ s1.2=s2.1→ False:=by
   intro s1 h1 s2 h2 p1 q1 p2 q2 e1 e2;rcases mem_image.mp h1 with ⟨r1,hr1,rfl⟩;rcases mem_image.mp h2 with ⟨r2,hr2,rfl⟩;exact hbl T hTV r1 hr1 r2 hr2 p1 q1 p2 q2 e1 e2
  have hep:=hea T hTV hT2
  have her:w T≤2:=by
   have hμ:=z2d (hn.1 T hTV).1 (fun s hs=>⟨(hep s hs).1,(hep s hs).2.1⟩) (hn.1 T hTV).2 heo;dsimp[w];linarith
  have hes:∀ (side:Bool),(∀ r∈mkB T,if side=true then #(r.1\C)=2∧#(r.2\C)=1 else #(r.1\C)=1∧#(r.2\C)=2)→
   #(mkB T)≤2:=by
   intro side hor
   by_contra hgt;have h3:3≤#(mkB T):=by omega
   rcases Finset.exists_subset_card_eq h3 with ⟨S,hSB,hSc⟩;rcases Finset.card_eq_three.mp hSc with ⟨r1,r2,r3,h12,h13,h23,hSeq⟩
   have h1B:=hSB (by rw[hSeq];exact Finset.mem_insert_self r1 _)
   have h2B:=hSB (by rw[hSeq];exact Finset.mem_insert_of_mem (Finset.mem_insert_self r2 _))
   have h3B:=hSB (by rw[hSeq];exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self r3)))
   have hTC:=mem_powerset.mp (mem_filter.mp hTV).1;have hTs:=card_sdiff_add_card_eq_card hTC;by_cases hs:side=true
   · have hew:∀ r∈({r1,r2,r3}:Finset (SRow (ZMod N))),r.2∩C=C\T∧∃ u∈T,r.1∩C={u}:=fun r hr=>by
      have hrB:r∈mkB T:=hSB (hSeq ▸ hr);have hf:=mem_filter.mp hrB;have hc:=mem_filter.mp hf.1;have ho:=hor r hrB;rw[if_pos hs] at ho;have h1s:=Finset.card_sdiff_add_card_inter r.1 C;have h2s:=Finset.card_sdiff_add_card_inter r.2 C;have hey:=(hav r (mem_filter.mp hf.1).1).1;have hbe:r.2∩C⊆C\T:=fun z hz=>mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun h=>disjoint_left.mp hc.2.2 (mem_inter.mp hz).1 h⟩
      rcases card_eq_one.mp (show #(r.1∩C)=1 by omega) with ⟨u,hu⟩
      exact ⟨eq_of_subset_of_card_le hbe (by omega),u,hc.2.1 (hu ▸ Finset.mem_singleton_self u),hu⟩
     rcases hew r1 (by simp) with ⟨q1,u1,hu1,p1⟩
     rcases hew r2 (by simp) with ⟨q2,u2,hu2,p2⟩
     rcases hew r3 (by simp) with ⟨q3,u3,hu3,p3⟩
     have hez:u1=u2∨u1=u3∨u2=u3:=by
      by_contra hall;push Not at hall
      have:=card_le_card (s:=({u1,u2,u3}:Finset (ZMod N))) (t:=T)
       (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl <;> assumption)
      rw[hT2,card_insert_of_notMem (by simp[hall.1,hall.2.1]),Finset.card_pair hall.2.2] at this;omega
     have hfa:z4 ({(r1.1\C,r1.2\C),(r2.1\C,r2.2\C),(r3.1\C,r3.2\C)}:Finset (SRow (ZMod N))):=
      z50 (hn.1 T hTV).2 fun s hs' =>by
       simp only[mem_insert,mem_singleton] at hs';rcases hs' with rfl | rfl | rfl
       · exact Finset.mem_image_of_mem _ (mem_filter.mp h1B).1
       · exact Finset.mem_image_of_mem _ (mem_filter.mp h2B).1
       · exact Finset.mem_image_of_mem _ (mem_filter.mp h3B).1
     have hfb:∀ s∈({(r1.1\C,r1.2\C),(r2.1\C,r2.2\C),(r3.1\C,r3.2\C)}:Finset (SRow (ZMod N))),
      s.1⊆E\C∧s.2⊆E\C∧Disjoint s.1 s.2:=fun s hs' =>
      (hn.1 T hTV).1 s (by
       simp only[mem_insert,mem_singleton] at hs';rcases hs' with rfl | rfl | rfl
       · exact Finset.mem_image_of_mem _ (mem_filter.mp h1B).1
       · exact Finset.mem_image_of_mem _ (mem_filter.mp h2B).1
       · exact Finset.mem_image_of_mem _ (mem_filter.mp h3B).1)
     have hfc:∀ s∈({(r1.1\C,r1.2\C),(r2.1\C,r2.2\C),(r3.1\C,r3.2\C)}:Finset (SRow (ZMod N))),#s.1=2∧#s.2=1:=fun s hs' =>by
      simp only[mem_insert,mem_singleton] at hs';rcases hs' with rfl | rfl | rfl
      · have:=hor r1 h1B;rwa [if_pos hs] at this
      · have:=hor r2 h2B;rwa [if_pos hs] at this
      · have:=hor r3 h3B;rwa [if_pos hs] at this
     have hfd:(r1.1\C,r1.2\C)≠(r2.1\C,r2.2\C):=fun h=>h12 (has T hTV (mem_filter.mp h1B).1 (mem_filter.mp h2B).1 h);have hfe:(r1.1\C,r1.2\C)≠(r3.1\C,r3.2\C):=fun h=>h13 (has T hTV (mem_filter.mp h1B).1 (mem_filter.mp h3B).1 h);have hff:(r2.1\C,r2.2\C)≠(r3.1\C,r3.2\C):=fun h=>h23 (has T hTV (mem_filter.mp h2B).1 (mem_filter.mp h3B).1 h);rcases hez with h | h | h
     · have hd:=z47 (sdiff_subset.trans hEA) hinj hfb hfa hfc hfd hfe hff;have d1:=hbk r1 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h1B).1).1).1;have d2:=hbk r2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h2B).1).1).1;rw[p1,q1,sum_singleton] at d1;rw[p2,q2,sum_singleton,← h] at d2;exact hd (d1.trans d2.symm)
     · have hfg:({(r1.1\C,r1.2\C),(r3.1\C,r3.2\C),(r2.1\C,r2.2\C)}:Finset (SRow (ZMod N)))⊆
        {(r1.1\C,r1.2\C),(r2.1\C,r2.2\C),(r3.1\C,r3.2\C)}:=by
        intro z hz;simp only[mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl | rfl | rfl;exact Or.inl rfl;exact Or.inr (Or.inr rfl);exact Or.inr (Or.inl rfl)
       have hd:=z47 (sdiff_subset.trans hEA) hinj
        (fun s hs' =>hfb s (hfg hs')) (z50 hfa hfg)
        (fun s hs' =>hfc s (hfg hs')) hfe hfd hff.symm
       have d1:=hbk r1 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h1B).1).1).1;have d3:=hbk r3 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h3B).1).1).1;rw[p1,q1,sum_singleton] at d1;rw[p3,q3,sum_singleton,← h] at d3;exact hd (d1.trans d3.symm)
     · have hfg:({(r2.1\C,r2.2\C),(r3.1\C,r3.2\C),(r1.1\C,r1.2\C)}:Finset (SRow (ZMod N)))⊆
        {(r1.1\C,r1.2\C),(r2.1\C,r2.2\C),(r3.1\C,r3.2\C)}:=by
        intro z hz;simp only[mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl | rfl | rfl;exact Or.inr (Or.inl rfl);exact Or.inr (Or.inr rfl);exact Or.inl rfl
       have hd:=z47 (sdiff_subset.trans hEA) hinj
        (fun s hs' =>hfb s (hfg hs')) (z50 hfa hfg)
        (fun s hs' =>hfc s (hfg hs')) hff hfd.symm hfe.symm
       have d2:=hbk r2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h2B).1).1).1;have d3:=hbk r3 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h3B).1).1).1;rw[p2,q2,sum_singleton] at d2;rw[p3,q3,sum_singleton,← h] at d3;exact hd (d2.trans d3.symm)
   · have hew:∀ r∈({r1,r2,r3}:Finset (SRow (ZMod N))),r.1∩C=T∧∃ u∈C\T,r.2∩C={u}:=fun r hr=>by
      have hrB:r∈mkB T:=hSB (hSeq ▸ hr);have hf:=mem_filter.mp hrB;have hc:=mem_filter.mp hf.1;have ho:=hor r hrB;rw[if_neg hs] at ho;have h1s:=Finset.card_sdiff_add_card_inter r.1 C;have h2s:=Finset.card_sdiff_add_card_inter r.2 C;have hey:=(hav r (mem_filter.mp hf.1).1).1;have hbe:r.2∩C⊆C\T:=fun z hz=>mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun h=>disjoint_left.mp hc.2.2 (mem_inter.mp hz).1 h⟩
      rcases card_eq_one.mp (show #(r.2∩C)=1 by omega) with ⟨u,hu⟩
      exact ⟨eq_of_subset_of_card_le hc.2.1 (by omega),u,hbe (hu ▸ Finset.mem_singleton_self u),hu⟩
     rcases hew r1 (by simp) with ⟨p1,u1,hu1,q1⟩
     rcases hew r2 (by simp) with ⟨p2,u2,hu2,q2⟩
     rcases hew r3 (by simp) with ⟨p3,u3,hu3,q3⟩
     have hez:u1=u2∨u1=u3∨u2=u3:=by
      by_contra hall;push Not at hall
      have:=card_le_card (s:=({u1,u2,u3}:Finset (ZMod N))) (t:=C\T)
       (fun z hz=>by simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl <;> assumption)
      have hCT2:#(C\T)=2:=by omega
      rw[hCT2,card_insert_of_notMem (by simp[hall.1,hall.2.1]),Finset.card_pair hall.2.2] at this;omega
     have hfi:∀ s∈({(r1.2\C,r1.1\C),(r2.2\C,r2.1\C),(r3.2\C,r3.1\C)}:Finset (SRow (ZMod N))),
      s.1⊆E\C∧s.2⊆E\C∧Disjoint s.1 s.2:=fun s hs' =>by
      have hcv:s.swap∈res T:=by
       simp only[mem_insert,mem_singleton] at hs';rcases hs' with rfl | rfl | rfl
       · exact Finset.mem_image_of_mem _ (mem_filter.mp h1B).1
       · exact Finset.mem_image_of_mem _ (mem_filter.mp h2B).1
       · exact Finset.mem_image_of_mem _ (mem_filter.mp h3B).1
      have:=(hn.1 T hTV).1 s.swap hcv
      exact ⟨this.2.1,this.1,this.2.2.symm⟩
     have hfj:z4 ({(r1.2\C,r1.1\C),(r2.2\C,r2.1\C),(r3.2\C,r3.1\C)}:Finset (SRow (ZMod N))):=fun s1 h1 s2 h2 hnr=>by
      have hm1:s1.swap∈res T:=by
       simp only[mem_insert,mem_singleton] at h1;rcases h1 with rfl | rfl | rfl
       · exact Finset.mem_image_of_mem _ (mem_filter.mp h1B).1
       · exact Finset.mem_image_of_mem _ (mem_filter.mp h2B).1
       · exact Finset.mem_image_of_mem _ (mem_filter.mp h3B).1
      have hm2:s2.swap∈res T:=by
       simp only[mem_insert,mem_singleton] at h2;rcases h2 with rfl | rfl | rfl
       · exact Finset.mem_image_of_mem _ (mem_filter.mp h1B).1
       · exact Finset.mem_image_of_mem _ (mem_filter.mp h2B).1
       · exact Finset.mem_image_of_mem _ (mem_filter.mp h3B).1
      have:=(hn.1 T hTV).2 s2.swap hm2 s1.swap hm1 (fun h=>hnr (Prod.swap_injective h.symm))
      simpa[inter_comm] using this
     have hfn:∀ s∈({(r1.2\C,r1.1\C),(r2.2\C,r2.1\C),(r3.2\C,r3.1\C)}:Finset (SRow (ZMod N))),#s.1=2∧#s.2=1:=fun s hs' =>by
      simp only[mem_insert,mem_singleton] at hs';rcases hs' with rfl | rfl | rfl
      · have:=hor r1 h1B;rw[if_neg hs] at this;exact ⟨this.2,this.1⟩
      · have:=hor r2 h2B;rw[if_neg hs] at this;exact ⟨this.2,this.1⟩
      · have:=hor r3 h3B;rw[if_neg hs] at this;exact ⟨this.2,this.1⟩
     have hfd:(r1.2\C,r1.1\C)≠(r2.2\C,r2.1\C):=fun h=>h12 (has T hTV (mem_filter.mp h1B).1 (mem_filter.mp h2B).1 (Prod.swap_injective h));have hfe:(r1.2\C,r1.1\C)≠(r3.2\C,r3.1\C):=fun h=>h13 (has T hTV (mem_filter.mp h1B).1 (mem_filter.mp h3B).1 (Prod.swap_injective h));have hff:(r2.2\C,r2.1\C)≠(r3.2\C,r3.1\C):=fun h=>h23 (has T hTV (mem_filter.mp h2B).1 (mem_filter.mp h3B).1 (Prod.swap_injective h));rcases hez with h | h | h
     · have hd:=z47 (sdiff_subset.trans hEA) hinj hfi hfj hfn hfd hfe hff;have d1:=hbk r1 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h1B).1).1).1;have d2:=hbk r2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h2B).1).1).1;rw[p1,q1,sum_singleton] at d1;rw[p2,q2,sum_singleton,← h] at d2
       exact hd (by linear_combination d2 - d1)
     · have hfg:({(r1.2\C,r1.1\C),(r3.2\C,r3.1\C),(r2.2\C,r2.1\C)}:Finset (SRow (ZMod N)))⊆
        {(r1.2\C,r1.1\C),(r2.2\C,r2.1\C),(r3.2\C,r3.1\C)}:=by
        intro z hz;simp only[mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl | rfl | rfl;exact Or.inl rfl;exact Or.inr (Or.inr rfl);exact Or.inr (Or.inl rfl)
       have hd:=z47 (sdiff_subset.trans hEA) hinj
        (fun s hs' =>hfi s (hfg hs')) (z50 hfj hfg)
        (fun s hs' =>hfn s (hfg hs')) hfe hfd hff.symm
       have d1:=hbk r1 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h1B).1).1).1;have d3:=hbk r3 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h3B).1).1).1;rw[p1,q1,sum_singleton] at d1;rw[p3,q3,sum_singleton,← h] at d3
       exact hd (by linear_combination d3 - d1)
     · have hfg:({(r2.2\C,r2.1\C),(r3.2\C,r3.1\C),(r1.2\C,r1.1\C)}:Finset (SRow (ZMod N)))⊆
        {(r1.2\C,r1.1\C),(r2.2\C,r2.1\C),(r3.2\C,r3.1\C)}:=by
        intro z hz;simp only[mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl | rfl | rfl;exact Or.inr (Or.inl rfl);exact Or.inr (Or.inr rfl);exact Or.inl rfl
       have hd:=z47 (sdiff_subset.trans hEA) hinj
        (fun s hs' =>hfi s (hfg hs')) (z50 hfj hfg)
        (fun s hs' =>hfn s (hfg hs')) hff hfd.symm hfe.symm
       have d2:=hbk r2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h2B).1).1).1;have d3:=hbk r3 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h3B).1).1).1;rw[p2,q2,sum_singleton] at d2;rw[p3,q3,sum_singleton,← h] at d3
       exact hd (by linear_combination d3 - d2)
  refine ⟨her,?_,?_,?_⟩
  ·
   intro hC0 hB0 A_T hAT_sub hAT_22 h22_class ⟨δA,hAT_d⟩;have hTC:=mem_powerset.mp (mem_filter.mp hTV).1
   let M_res:=(res T).filter fun s=>s∉A_T.image (fun r=>(r.1\C,r.2\C))∧#s.1=2∧#s.2=2
   let V_res:=A_T.image fun r=>(r.1\C,r.2\C)
   have hfo:V_res⊆res T:=Finset.image_subset_image hAT_sub;have hfp:Disjoint M_res V_res:=disjoint_left.mpr fun s h1 h2=>(mem_filter.mp h1).2.1 h2;have hfq:M_res∪V_res⊆res T:=union_subset (filter_subset _ _) hfo
   have hfr:∀ s∈res T,(#s.1=2∧#s.2=2)∨3≤#s.1∨3≤#s.2:=fun s hs=>by
    rcases mem_image.mp hs with ⟨r,hr,rfl⟩;have h3:=hav r (mem_filter.mp hr).1
    set p:=#(r.1\C);set q:=#(r.2\C)
    have hne_pq:1≤ p∧1≤ q:=
     ⟨card_pos.mpr (hep _ hs).1,card_pos.mpr (hep _ hs).2.1⟩
    have hge4:4≤ p+q:=by
     by_cases h4:4≤#r.1
     · have hr4:=(hbf T hTV r hr h4).2.1 hT2;dsimp only[p,q];omega
     · have haw:=(hbj T hTV r hr).1
       have hft:p+q≠3:=fun h3s=>by
        have:=(hdp T hTV r hr).mp h3s
        exact absurd (card_eq_zero.mp hB0) (Finset.nonempty_iff_ne_empty.mp ⟨r,this⟩)
       have hne2s:p+q≠2:=fun h2s=>by
        rcases (hdq T hTV r hr).mp h2s with hC | ⟨hr3,hsum4,hor1⟩
        · exact absurd (card_eq_zero.mp hC0) (Finset.nonempty_iff_ne_empty.mp ⟨r,hC⟩)
        · have hc1:=Finset.card_sdiff_add_card_inter r.1 C
          have hc2:=Finset.card_sdiff_add_card_inter r.2 C;have heq3:#r.2=3:=h3.1.symm.trans hr3;rcases hor1 with h1 | h1 <;> omega
       omega
    by_cases h22:p=2∧q=2
    · exact Or.inl h22
    · by_cases h3p:3≤ p
      · exact Or.inr (Or.inl h3p)
      · exact Or.inr (Or.inr (by omega))
   have hfv:∀ s∈res T,(#s.1=2∧#s.2=2)↔s∈M_res∪V_res:=fun s hs=>by
    constructor
    · intro h22;by_cases hv:s∈V_res;exact Finset.mem_union_right _ hv;exact Finset.mem_union_left _ (mem_filter.mpr ⟨hs,hv,h22⟩)
    · intro hm;rcases mem_union.mp hm with h1 | h2
      · exact (mem_filter.mp h1).2.2
      · rcases mem_image.mp h2 with ⟨r,hr,rfl⟩;exact hAT_22 r hr
   have hM_d:∀ s∈M_res,#s.1=2∧#s.2=2∧ ∑ z∈s.1,z - ∑ z∈s.2,z=δ - (∑ z∈T,z - ∑ z∈C\T,z):=by
    intro s hs;have ⟨hsr,hnv,h22⟩:=mem_filter.mp hs;rcases mem_image.mp hsr with ⟨r,hr,rfl⟩;have hr4:#r.1=4:=(h22_class r hr h22.1 h22.2).resolve_left fun h=>hnv (Finset.mem_image_of_mem _ h);have hsz:=haz T hTV r hr;have heq:=(hav r (mem_filter.mp hr).1).1;have hTs:=card_sdiff_add_card_eq_card hTC
    have h1C:r.1∩C=T:=eq_of_subset_of_card_le (mem_filter.mp hr).2.1 (by have:=Finset.card_sdiff_add_card_inter r.1 C;dsimp only at h22;omega)
    have h2C:r.2∩C=C\T:=eq_of_subset_of_card_le
     (fun z hz=>mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun h=>disjoint_left.mp (mem_filter.mp hr).2.2 (mem_inter.mp hz).1 h⟩)
     (by have:=Finset.card_sdiff_add_card_inter r.2 C;dsimp only at h22;omega)
    have hd:=hbk r (mem_sdiff.mp (mem_filter.mp hr).1).1;rw[h1C,h2C] at hd;exact ⟨h22.1,h22.2,hd⟩
   have hV_d:∀ s∈V_res,#s.1=2∧#s.2=2∧ ∑ z∈s.1,z - ∑ z∈s.2,z=δA:=by
    intro s hs;rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact ⟨(hAT_22 r hr).1,(hAT_22 r hr).2,hAT_d r hr⟩
   have hb:=z37 hN (sdiff_subset.trans hEA) hA hinj (hn.1 T hTV).1 (hn.1 T hTV).2
    (fun s hs=>⟨(hep s hs).1,(hep s hs).2.1⟩) hfr hfp hfq hfv hM_d hV_d
   have hVc:#V_res=#A_T:=card_image_of_injOn (Set.InjOn.mono hAT_sub (has T hTV));rw[hVc] at hb;dsimp[w];linarith
  ·
   intro hC0 hB1
   have hfz:∀ r∈comp T,3≤#(r.1\C)+#(r.2\C):=fun r hr=>by
    have hge2:=(hbj T hTV r hr).1
    by_contra hlt;have h2s:#(r.1\C)+#(r.2\C)=2:=by omega
    rcases (hdq T hTV r hr).mp h2s with hC | ⟨_,_,hor1⟩
    · exact absurd (card_eq_zero.mp hC0) (Finset.nonempty_iff_ne_empty.mp ⟨r,hC⟩)
    · have:=hep (r.1\C,r.2\C) (Finset.mem_image_of_mem _ hr)
      have hsz:=haz T hTV r hr;rcases hor1 with h1 | h1 <;> omega
   by_cases hpp:(∃ r1∈mkB T,#(r1.1\C)=2∧#(r1.2\C)=1)∧(∃ r2∈mkB T,#(r2.1\C)=1∧#(r2.2\C)=2)
   · have hbi:=hdr T hTV hpp.1 hpp.2
     have h22_0:#((res T).filter fun s=>#s.1=2∧#s.2=2)=0:=by
      rcases hpp.1 with ⟨r1,h1,h1p,h1q⟩;rcases hpp.2 with ⟨r2,h2,h2p,h2q⟩;have hc1:=(mem_filter.mp h1).1;have hc2:=(mem_filter.mp h2).1;rw[card_eq_zero,eq_empty_iff_forall_notMem];intro s hs;have ⟨hsr,hp2,hq2⟩:=mem_filter.mp hs;have h1r:=Finset.mem_image_of_mem (fun r:SRow (ZMod N)=>(r.1\C,r.2\C)) hc1;have h2r:=Finset.mem_image_of_mem (fun r:SRow (ZMod N)=>(r.1\C,r.2\C)) hc2
      have hgb:s≠(r1.1\C,r1.2\C):=fun h=>by rw[h] at hq2;dsimp only at hq2;omega
      have haw:s≠(r2.1\C,r2.2\C):=fun h=>by rw[h] at hp2;dsimp only at hp2;omega
      have hcg:(r1.1\C,r1.2\C)≠(r2.1\C,r2.2\C):=fun h=>by
       have:=congrArg (fun z:SRow (ZMod N)=>#z.1) h;dsimp only at this;omega
      rcases card_eq_one.mp h1q with ⟨y,hy⟩;rcases card_eq_one.mp h2p with ⟨x,hx⟩
      have hxy:y=x:=by
       rcases ((hn.1 T hTV).2 _ h2r _ h1r hcg.symm).1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;dsimp only at z1 z2;rw[hx,mem_singleton] at z1;rw[hy,mem_singleton] at z2;exact z2.symm.trans z1
      have ⟨z1,hz1⟩:=((hn.1 T hTV).2 s hsr _ h1r hgb).1;have ⟨z2,hz2⟩:=((hn.1 T hTV).2 s hsr _ h2r haw).2
      have hzy:y∈s.1:=by have ⟨a1,a2⟩:=mem_inter.mp hz1;dsimp only at a2;rw[hy,mem_singleton] at a2;exact a2 ▸ a1
      have hzx:x∈s.2:=by have ⟨a1,a2⟩:=mem_inter.mp hz2;dsimp only at a1;rw[hx,mem_singleton] at a1;exact a1 ▸ a2
      exact disjoint_left.mp ((hn.1 T hTV).1 s hsr).2.2 hzy (hxy ▸ hzx)
     exact ⟨by omega,by rw[hbi.1,hbi.2.2];norm_num,fun _ => by omega,fun _ _ => hbi.2.2⟩
   · have hgc:(∀ r∈mkB T,#(r.1\C)=2∧#(r.2\C)=1)∨(∀ r∈mkB T,#(r.1\C)=1∧#(r.2\C)=2):=by
      have hgd:∀ r∈mkB T,(#(r.1\C)=2∧#(r.2\C)=1)∨(#(r.1\C)=1∧#(r.2\C)=2):=fun r hr=>by
       have h3:=(hdp T hTV r (mem_filter.mp hr).1).mpr hr;have hgf:=hep (r.1\C,r.2\C) (Finset.mem_image_of_mem _ (mem_filter.mp hr).1);have h1p:1≤#(r.1\C):=card_pos.mpr hgf.1;have h2p:1≤#(r.2\C):=card_pos.mpr hgf.2.1;omega
      by_cases h1:∃ r1∈mkB T,#(r1.1\C)=2∧#(r1.2\C)=1
      · left;intro r hr;exact (hgd r hr).resolve_right fun h2=>hpp ⟨h1,r,hr,h2⟩
      · right;intro r hr;exact (hgd r hr).resolve_left fun h2=>h1 ⟨r,hr,h2⟩
     have hle2:#(mkB T)≤2:=by
      rcases hgc with h | h
      · exact hes true fun r hr=>by simp[h r hr]
      · exact hes false fun r hr=>by simp[h r hr]
     refine ⟨hle2,?_,?_,fun h1 h2=>absurd ⟨h1,h2⟩ hpp⟩
     · have hgj:#(mkB T)=1∨#(mkB T)=2:=by omega
       rcases hgj with ht1 | ht2
       · rcases card_eq_one.mp ht1 with ⟨r1,hr1_eq⟩
         have hgk:r1∈mkB T:=by rw[hr1_eq];simp
         have hgl:∀ s∈(res T).erase (r1.1\C,r1.2\C),4≤#s.1+#s.2:=fun s hs=>by
          have ⟨hne_s,hsr⟩:=mem_erase.mp hs;rcases mem_image.mp hsr with ⟨r,hr,rfl⟩;have h3:=hfz r hr
          have hft:#(r.1\C)+#(r.2\C)≠3:=fun h=>by
           have:r∈mkB T:=(hdp T hTV r hr).mp h
           rw[hr1_eq,mem_singleton] at this;exact hne_s (by rw[this])
          dsimp only;omega
         have hμ:μ T≤5 / 16:=by
          have hgm:∀ s∈res T,s.1.Nonempty∧s.2.Nonempty∧3≤#s.1+#s.2:=fun s hs=>by
           rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact ⟨(hep _ hs).1,(hep _ hs).2.1,hfz r hr⟩
          rcases hgc with h | h
          · exact z48 (hn.1 T hTV).1 (hn.1 T hTV).2 hgm
             (Finset.mem_image_of_mem _ (mem_filter.mp hgk).1) (h r1 hgk) hgl
          · have hfl:=z11 (hn.1 T hTV).1 (hn.1 T hTV).2;have hb:=z48 hfl.1 hfl.2.1
             (fun s hs=>by rcases mem_image.mp hs with ⟨t,ht,rfl⟩;have:=hgm t ht;exact ⟨this.2.1,this.1,by dsimp[Prod.swap];omega⟩)
             (Finset.mem_image_of_mem Prod.swap (Finset.mem_image_of_mem _ (mem_filter.mp hgk).1))
             ⟨(h r1 hgk).2,(h r1 hgk).1⟩
             (fun s hs=>by
              have ⟨hns,hsm⟩:=mem_erase.mp hs;rcases mem_image.mp hsm with ⟨t,ht,rfl⟩
              have:=hgl t (mem_erase.mpr ⟨fun he=>hns (by rw[he]),ht⟩);dsimp[Prod.swap];omega)
            linarith [hfl.2.2]
         rw[ht1];dsimp[w];linarith
       · rcases card_eq_two.mp ht2 with ⟨r1,r2,hds,hBeq⟩
         have hgk:r1∈mkB T:=by rw[hBeq];simp
         have hgo:r2∈mkB T:=by rw[hBeq];simp
         have hgl:∀ s∈(res T)\{(r1.1\C,r1.2\C),(r2.1\C,r2.2\C)},4≤#s.1+#s.2:=fun s hs=>by
          have ⟨hsr,hns⟩:=mem_sdiff.mp hs;rcases mem_image.mp hsr with ⟨r,hr,rfl⟩;have h3:=hfz r hr
          have hft:#(r.1\C)+#(r.2\C)≠3:=fun h=>by
           have:r∈mkB T:=(hdp T hTV r hr).mp h
           rw[hBeq] at this;simp only[mem_insert,mem_singleton] at this
           exact hns (by rcases this with rfl | rfl <;> simp)
          dsimp only;omega
         have hgp:∀ a∈(res T)\{(r1.1\C,r1.2\C),(r2.1\C,r2.2\C)},
          ∀ b∈(res T)\{(r1.1\C,r1.2\C),(r2.1\C,r2.2\C)},
          #a.1=3→#a.2=1→#b.1=3→#b.2=1→
          ∀ y1 y2:ZMod N,r1.2\C={y1}→ r2.2\C={y2}→
          a.1\{y1,y2}=b.2→ a.2=b.1\{y1,y2}→ False:=by
          intro a ha _b _hb ha1 ha2 _hb1 _hb2 _y1 _y2 _hy1 _hy2 _e1 _e2;rcases mem_image.mp (mem_sdiff.mp ha).1 with ⟨ra,hra,rfl⟩;dsimp only at ha1 ha2;have hTC:=mem_powerset.mp (mem_filter.mp hTV).1;have hTs:=card_sdiff_add_card_eq_card hTC;have heq:=(hav ra (mem_filter.mp hra).1).1;have hc1:=Finset.card_sdiff_add_card_inter ra.1 C;have hc2:=Finset.card_sdiff_add_card_inter ra.2 C;have h2le:#(ra.2∩C)≤#(C\T):=card_le_card fun z hz=>
           mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun h=>disjoint_left.mp (mem_filter.mp hra).2.2 (mem_inter.mp hz).1 h⟩
          have hdh:1≤#(ra.1∩C):=by
           rcases (hax ra (mem_filter.mp hra).1).1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;simp only[mem_insert,mem_singleton] at z2
           exact card_pos.mpr ⟨z,mem_inter.mpr ⟨z1,by rcases z2 with rfl | rfl <;> simp[C]⟩⟩
          omega
         have hμ:μ T≤11 / 32:=by
          rcases hgc with h | h
          · exact (z49 (hn.1 T hTV).1 (hn.1 T hTV).2
             (Finset.mem_image_of_mem _ (mem_filter.mp hgk).1)
             (Finset.mem_image_of_mem _ (mem_filter.mp hgo).1)
             (fun he=>hds (has T hTV (mem_filter.mp hgk).1 (mem_filter.mp hgo).1 he))
             (h r1 hgk) (h r2 hgo) hgl hgp).1
          · have hfl:=z11 (hn.1 T hTV).1 (hn.1 T hTV).2;have hle:=(z49 hfl.1 hfl.2.1
             (Finset.mem_image_of_mem Prod.swap (Finset.mem_image_of_mem _ (mem_filter.mp hgk).1))
             (Finset.mem_image_of_mem Prod.swap (Finset.mem_image_of_mem _ (mem_filter.mp hgo).1))
             (fun he=>hds (has T hTV (mem_filter.mp hgk).1 (mem_filter.mp hgo).1 (Prod.swap_injective he)))
             ⟨(h r1 hgk).2,(h r1 hgk).1⟩ ⟨(h r2 hgo).2,(h r2 hgo).1⟩
             (fun s hs=>by
              have ⟨hsm,hns⟩:=mem_sdiff.mp hs;rcases mem_image.mp hsm with ⟨t,ht,rfl⟩
              have:=hgl t (mem_sdiff.mpr ⟨ht,fun hm=>by
               simp only[mem_insert,mem_singleton] at hm hns
               push_neg at hns
               rcases hm with rfl | rfl
               · exact hns.1 rfl
               · exact hns.2 rfl⟩)
              dsimp[Prod.swap];omega)
             (fun a ha _b _hb p1 q1 _p2 _q2 _y1 _y2 _hy1 _hy2 _e1 _e2=>by
              have ⟨ham,_⟩:=mem_sdiff.mp ha;rcases mem_image.mp ham with ⟨ta,hta,rfl⟩;rcases mem_image.mp hta with ⟨ra,hra,rfl⟩;dsimp only[Prod.swap] at p1 q1;have hTC:=mem_powerset.mp (mem_filter.mp hTV).1;have heq:=(hav ra (mem_filter.mp hra).1).1;have hc1:=Finset.card_sdiff_add_card_inter ra.1 C;have hc2:=Finset.card_sdiff_add_card_inter ra.2 C;have h1le:#(ra.1∩C)≤#T:=card_le_card (mem_filter.mp hra).2.1
              have hdi:1≤#(ra.2∩C):=by
               rcases (hax ra (mem_filter.mp hra).1).2 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;simp only[mem_insert,mem_singleton] at z2
               exact card_pos.mpr ⟨z,mem_inter.mpr ⟨z1,by rcases z2 with rfl | rfl <;> simp[C]⟩⟩
              omega)).1
            linarith [hfl.2.2]
         rw[ht2];dsimp[w];linarith
     · intro ht2
       rcases card_eq_two.mp ht2 with ⟨r1,r2,hds,hBeq⟩
       have hgk:r1∈mkB T:=by rw[hBeq];simp
       have hgo:r2∈mkB T:=by rw[hBeq];simp
       have h1r:=Finset.mem_image_of_mem (fun r:SRow (ZMod N)=>(r.1\C,r.2\C)) (mem_filter.mp hgk).1;have h2r:=Finset.mem_image_of_mem (fun r:SRow (ZMod N)=>(r.1\C,r.2\C)) (mem_filter.mp hgo).1;have hcg:(r1.1\C,r1.2\C)≠(r2.1\C,r2.2\C):=fun he=>hds (has T hTV (mem_filter.mp hgk).1 (mem_filter.mp hgo).1 he)
       by_contra hgt;have h2c:2≤#((res T).filter fun s=>#s.1=2∧#s.2=2):=by omega
       rcases Finset.exists_subset_card_eq h2c with ⟨S,hSF,hSc⟩;rcases card_eq_two.mp hSc with ⟨a,b,hab',hSeq⟩
       have haF:=hSF (by rw[hSeq];exact Finset.mem_insert_self a _)
       have hbF:=hSF (by rw[hSeq];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
       have haR:=(mem_filter.mp haF).1;have hbR:=(mem_filter.mp hbF).1;have hgw:=(mem_filter.mp haF).2;have hgx:=(mem_filter.mp hbF).2;rcases hgc with h | h
       · rcases card_eq_one.mp (h r1 hgk).2 with ⟨y1,hy1⟩
         rcases card_eq_one.mp (h r2 hgo).2 with ⟨y2,hy2⟩
         have hgy:y1≠ y2:=fun he=>by
          have hm:=z45 (hn.1 T hTV).2 h2r hy2 h1r hcg;exact disjoint_left.mp ((hn.1 T hTV).1 _ h1r).2.2 hm (he ▸ hy1 ▸ Finset.mem_singleton_self y1)
         have hpa:a.1={y1,y2}:=(eq_of_subset_of_card_le
          (fun z hz=>by
           simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl
           · exact z45 (hn.1 T hTV).2 h1r hy1 haR (fun he=>by rw[he] at hgw;dsimp only at hgw;have:=(h r1 hgk).2;omega)
           · exact z45 (hn.1 T hTV).2 h2r hy2 haR (fun he=>by rw[he] at hgw;dsimp only at hgw;have:=(h r2 hgo).2;omega))
          (by rw[hgw.1,Finset.card_pair hgy])).symm
         have hpb:b.1={y1,y2}:=(eq_of_subset_of_card_le
          (fun z hz=>by
           simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl
           · exact z45 (hn.1 T hTV).2 h1r hy1 hbR (fun he=>by rw[he] at hgx;dsimp only at hgx;have:=(h r1 hgk).2;omega)
           · exact z45 (hn.1 T hTV).2 h2r hy2 hbR (fun he=>by rw[he] at hgx;dsimp only at hgx;have:=(h r2 hgo).2;omega))
          (by rw[hgx.1,Finset.card_pair hgy])).symm
         rcases ((hn.1 T hTV).2 a haR b hbR hab').1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;exact disjoint_left.mp ((hn.1 T hTV).1 b hbR).2.2 (hpb ▸ hpa ▸ z1) z2
       · have hfl:=z11 (hn.1 T hTV).1 (hn.1 T hTV).2
         rcases card_eq_one.mp (h r1 hgk).1 with ⟨x1,hx1⟩;rcases card_eq_one.mp (h r2 hgo).1 with ⟨x2,hx2⟩
         have hhb:x1≠ x2:=fun he=>by
          have hm:=z45 hfl.2.1 (Finset.mem_image_of_mem Prod.swap h2r) hx2 (Finset.mem_image_of_mem Prod.swap h1r) (fun e=>hcg (Prod.swap_injective e));exact disjoint_left.mp (hfl.1 _ (Finset.mem_image_of_mem Prod.swap h1r)).2.2 hm (he ▸ hx1 ▸ Finset.mem_singleton_self x1)
         have hqa:a.2={x1,x2}:=(eq_of_subset_of_card_le
          (fun z hz=>by
           simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl
           · exact z45 hfl.2.1 (Finset.mem_image_of_mem Prod.swap h1r) hx1 (Finset.mem_image_of_mem Prod.swap haR) (fun he=>by have:=congrArg (fun u:SRow (ZMod N)=>#u.2) he;dsimp only[Prod.swap] at this;have:=(h r1 hgk).1;omega)
           · exact z45 hfl.2.1 (Finset.mem_image_of_mem Prod.swap h2r) hx2 (Finset.mem_image_of_mem Prod.swap haR) (fun he=>by have:=congrArg (fun u:SRow (ZMod N)=>#u.2) he;dsimp only[Prod.swap] at this;have:=(h r2 hgo).1;omega))
          (by rw[hgw.2,Finset.card_pair hhb])).symm
         have hqb:b.2={x1,x2}:=(eq_of_subset_of_card_le
          (fun z hz=>by
           simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl
           · exact z45 hfl.2.1 (Finset.mem_image_of_mem Prod.swap h1r) hx1 (Finset.mem_image_of_mem Prod.swap hbR) (fun he=>by have:=congrArg (fun u:SRow (ZMod N)=>#u.2) he;dsimp only[Prod.swap] at this;have:=(h r1 hgk).1;omega)
           · exact z45 hfl.2.1 (Finset.mem_image_of_mem Prod.swap h2r) hx2 (Finset.mem_image_of_mem Prod.swap hbR) (fun he=>by have:=congrArg (fun u:SRow (ZMod N)=>#u.2) he;dsimp only[Prod.swap] at this;have:=(h r2 hgo).1;omega))
          (by rw[hgx.2,Finset.card_pair hhb])).symm
         rcases ((hn.1 T hTV).2 a haR b hbR hab').1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;exact disjoint_left.mp ((hn.1 T hTV).1 a haR).2.2 z1 (hqa ▸ hqb ▸ z2)
  ·
   intro hC1
   rcases card_pos.mp (by omega:0<#(mkC T)) with ⟨rC,hrC⟩;have hhe:=(mem_filter.mp hrC).1;have hhf:=(mem_filter.mp hrC).2;have hTC:=mem_powerset.mp (mem_filter.mp hTV).1;have hTs:=card_sdiff_add_card_eq_card hTC;have hc1:=Finset.card_sdiff_add_card_inter rC.1 C;have hc2:=Finset.card_sdiff_add_card_inter rC.2 C;have heqC:=(hav rC (mem_filter.mp hhe).1).1
   have h11:#(rC.1\C)=1∧#(rC.2\C)=1:=⟨by omega,by omega⟩
   have h1C:rC.1∩C=T∧rC.2∩C=C\T:=
    ⟨eq_of_subset_of_card_le (mem_filter.mp hhe).2.1 (by omega),
     eq_of_subset_of_card_le (fun z hz=>mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun h=>disjoint_left.mp (mem_filter.mp hhe).2.2 (mem_inter.mp hz).1 h⟩) (by omega)⟩
   rcases card_eq_one.mp h11.1 with ⟨p,hp⟩;rcases card_eq_one.mp h11.2 with ⟨q,hq⟩
   have hpq_d:p - q=δ - (∑ z∈T,z - ∑ z∈C\T,z):=by
    have hd:=hbk rC (mem_sdiff.mp (mem_filter.mp hhe).1).1
    rwa [h1C.1,h1C.2,hp,hq,sum_singleton,sum_singleton] at hd
   have hhh:∀ s∈(res T).erase (rC.1\C,rC.2\C),3≤#s.1+#s.2:=fun s hs=>by
    have ⟨hne_s,hsr⟩:=mem_erase.mp hs;rcases mem_image.mp hsr with ⟨r,hr,rfl⟩;have hge:=(hbj T hTV r hr).1
    by_contra hlt;dsimp only at hlt;have h2s:#(r.1\C)+#(r.2\C)=2:=by omega
    rcases (hdq T hTV r hr).mp h2s with hC' | ⟨hr3,hsum4,hor1⟩
    · have hle1:=hed T hTV hT2;have hhj:r=rC:=card_le_one.mp hle1 r hC' rC hrC
      exact hne_s (by rw[hhj])
    · have hgf:=hep (r.1\C,r.2\C) hsr
      have h1p:=card_pos.mpr hgf.1;have h2p:=card_pos.mpr hgf.2.1;have hc1:=Finset.card_sdiff_add_card_inter r.1 C;have hc2:=Finset.card_sdiff_add_card_inter r.2 C;have heq3:#r.2=3:=(hav r (mem_filter.mp hr).1).1.symm.trans hr3;dsimp only at h1p h2p;rcases hor1 with h1 | h1 <;> omega
   have hhk:∀ (d0:ZMod N),∀ (a b:SRow (ZMod N)),
    a∈(res T).erase (rC.1\C,rC.2\C)→ b∈(res T).erase (rC.1\C,rC.2\C)→
    #a.1=2→#a.2=2→#b.1=2→#b.2=2→
    a.1.erase q=b.2.erase p→ a.2.erase p=b.1.erase q→
    (∑ z∈a.1,z - ∑ z∈a.2,z=d0)→(∑ z∈b.1,z - ∑ z∈b.2,z=d0)→ False:=by
    intro d0 a b ha hb p1 q1 p2 q2 e1 e2 da db;have hhl:=(qme ha);have hhm:=(qme hb)
    have hhn:q∈a.1:=by
     rcases ((hn.1 T hTV).2 a hhl _ (Finset.mem_image_of_mem _ hhe) (mem_erase.mp ha).1).1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;dsimp only at z2;rw[hq,mem_singleton] at z2;exact z2 ▸ z1
    have hho:p∈a.2:=by
     rcases ((hn.1 T hTV).2 a hhl _ (Finset.mem_image_of_mem _ hhe) (mem_erase.mp ha).1).2 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;dsimp only at z1;rw[hp,mem_singleton] at z1;exact z1 ▸ z2
    have hq_b:q∈b.1:=by
     rcases ((hn.1 T hTV).2 b hhm _ (Finset.mem_image_of_mem _ hhe) (mem_erase.mp hb).1).1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;dsimp only at z2;rw[hq,mem_singleton] at z2;exact z2 ▸ z1
    have hp_b:p∈b.2:=by
     rcases ((hn.1 T hTV).2 b hhm _ (Finset.mem_image_of_mem _ hhe) (mem_erase.mp hb).1).2 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;dsimp only at z1;rw[hp,mem_singleton] at z1;exact z1 ▸ z2
    rcases card_eq_one.mp (show #(a.1.erase q)=1 by rw[card_erase_of_mem hhn,p1]) with ⟨u,hu⟩
    rcases card_eq_one.mp (show #(a.2.erase p)=1 by rw[card_erase_of_mem hho,q1]) with ⟨v,hv⟩
    have hhr: ∑ z∈a.1,z=u+q:=by rw[← Finset.add_sum_erase a.1 (fun z=>z) hhn,hu,sum_singleton,add_comm]
    have hsa2: ∑ z∈a.2,z=v+p:=by rw[← Finset.add_sum_erase a.2 (fun z=>z) hho,hv,sum_singleton,add_comm]
    have hht: ∑ z∈b.1,z=v+q:=by rw[← Finset.add_sum_erase b.1 (fun z=>z) hq_b,← e2,hv,sum_singleton,add_comm]
    have hsb2: ∑ z∈b.2,z=u+p:=by rw[← Finset.add_sum_erase b.2 (fun z=>z) hp_b,← e1,hu,sum_singleton,add_comm]
    have h2uv:2*u=2*v:=by linear_combination da - db - hhr+hsa2+hht - hsb2
    have hhw:u∈a.1:=qme (hu ▸ Finset.mem_singleton_self u);have hhx:v∈a.2:=qme (hv ▸ Finset.mem_singleton_self v);have huv:=hinj (hEA (mem_sdiff.mp (((hn.1 T hTV).1 a hhl).1 hhw)).1)
     (hEA (mem_sdiff.mp (((hn.1 T hTV).1 a hhl).2.1 hhx)).1) h2uv
    exact disjoint_left.mp ((hn.1 T hTV).1 a hhl).2.2 hhw (huv ▸ hhx)
   have hhz:∀ rB∈mkB T,res T={(rC.1\C,rC.2\C),(rB.1\C,rB.2\C)}∧mkB T={rB}:=by
    intro rB hrB;have hia:=(mem_filter.mp hrB).1;have h3B:=(hdp T hTV rB hia).mpr hrB
    have hcg:(rB.1\C,rB.2\C)≠(rC.1\C,rC.2\C):=fun he=>by
     have:=congrArg (fun z:SRow (ZMod N)=>#z.1+#z.2) he;dsimp only at this;omega
    have hqB:q∈rB.1\C:=by
     rcases ((hn.1 T hTV).2 _ (Finset.mem_image_of_mem _ hia) _ (Finset.mem_image_of_mem _ hhe) hcg).1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;dsimp only at z2;rw[hq,mem_singleton] at z2;exact z2 ▸ z1
    have hpB:p∈rB.2\C:=by
     rcases ((hn.1 T hTV).2 _ (Finset.mem_image_of_mem _ hia) _ (Finset.mem_image_of_mem _ hhe) hcg).2 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;dsimp only at z1;rw[hp,mem_singleton] at z1;exact z1 ▸ z2
    have hdv:res T={(rC.1\C,rC.2\C),(rB.1\C,rB.2\C)}:=by
     ext s;constructor
     · intro hs;by_contra hns;simp only[mem_insert,mem_singleton,not_or] at hns
       have hqs:q∈s.1:=by
        rcases ((hn.1 T hTV).2 s hs _ (Finset.mem_image_of_mem _ hhe) hns.1).1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;dsimp only at z2;rw[hq,mem_singleton] at z2;exact z2 ▸ z1
       have hps:p∈s.2:=by
        rcases ((hn.1 T hTV).2 s hs _ (Finset.mem_image_of_mem _ hhe) hns.1).2 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;dsimp only at z1;rw[hp,mem_singleton] at z1;exact z1 ▸ z2
       have ⟨hc1',hc2' ⟩:=(hn.1 T hTV).2 s hs _ (Finset.mem_image_of_mem _ hia) hns.2;have h1c:=card_pos.mpr ⟨q,hqB⟩;have h2c:=card_pos.mpr ⟨p,hpB⟩;by_cases h1:#(rB.1\C)=1
       · rcases card_eq_one.mp h1 with ⟨u,hu⟩
         have huq:u=q:=(mem_singleton.mp (hu ▸ hqB)).symm;rcases hc2' with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;dsimp only at z1;rw[hu,huq,mem_singleton] at z1;exact disjoint_left.mp ((hn.1 T hTV).1 s hs).2.2 hqs (z1 ▸ z2)
       · have h2:#(rB.2\C)=1:=by omega
         rcases card_eq_one.mp h2 with ⟨v,hv⟩;have hvp:v=p:=(mem_singleton.mp (hv ▸ hpB)).symm;rcases hc1' with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;dsimp only at z2;rw[hv,hvp,mem_singleton] at z2;exact disjoint_left.mp ((hn.1 T hTV).1 s hs).2.2 (z2 ▸ z1) hps
     · intro hs;simp only[mem_insert,mem_singleton] at hs;exact hs.elim (· ▸ Finset.mem_image_of_mem _ hhe) (· ▸ Finset.mem_image_of_mem _ hia)
    have hdy:mkB T={rB}:=by
     ext r;constructor
     · intro hr;have hrc:=(mem_filter.mp hr).1;have h3r:=(hdp T hTV r hrc).mpr hr
       have hm:(r.1\C,r.2\C)∈res T:=Finset.mem_image_of_mem (fun x:SRow (ZMod N)=>(x.1\C,x.2\C)) hrc;rw[hdv] at hm;simp only[mem_insert,mem_singleton] at hm;rcases hm with h | h
       · have:=congrArg (fun z:SRow (ZMod N)=>#z.1+#z.2) h;dsimp only at this;omega
       · exact mem_singleton.mpr (has T hTV hrc hia h)
     · intro hr;rw[mem_singleton.mp hr];exact hrB
    exact ⟨hdv,hdy⟩
   have hij:#(mkB T)≤1:=by
    by_cases hB0:#(mkB T)=0;omega
    rcases card_pos.mp (by omega:0<#(mkB T)) with ⟨rB,hrB⟩;rw[(hhz rB hrB).2,card_singleton]
   have hik:#(mkB T)=1→#((res T).filter fun s=>#s.1=2∧#s.2=2)=0:=fun hB1=>by
    rcases card_eq_one.mp hB1 with ⟨rB,hrB_eq⟩
    have hrB:rB∈mkB T:=by rw[hrB_eq];simp
    have h3B:=(hdp T hTV rB (mem_filter.mp hrB).1).mpr hrB;rw[card_eq_zero,eq_empty_iff_forall_notMem];intro s hs;have ⟨hsr,hp2,hq2⟩:=mem_filter.mp hs;rw[(hhz rB hrB).1] at hsr;simp only[mem_insert,mem_singleton] at hsr;rcases hsr with rfl | rfl <;> (dsimp only at hp2 hq2;omega)
   refine ⟨hij,hik,?_⟩;intro hB0 A_T hAT_sub hAT_22 h22_class ⟨δA,hAT_d⟩
   have hil:#A_T≤1:=by
    by_contra hgt;have h2a:2≤#A_T:=by omega
    rcases Finset.exists_subset_card_eq h2a with ⟨S,hSA,hSc⟩;rcases card_eq_two.mp hSc with ⟨r1,r2,hne,hSeq⟩
    have h1A:=hSA (by rw[hSeq];exact Finset.mem_insert_self r1 _)
    have h2A:=hSA (by rw[hSeq];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self r2))
    have h1c:=hAT_sub h1A;have h2c:=hAT_sub h2A;have hip:=hAT_22 r1 h1A;have hiq:=hAT_22 r2 h2A
    have hgb:(r1.1\C,r1.2\C)≠(rC.1\C,rC.2\C):=fun h=>by
     have:=congrArg (fun z:SRow (ZMod N)=>#z.1) h;dsimp only at this;omega
    have haw:(r2.1\C,r2.2\C)≠(rC.1\C,rC.2\C):=fun h=>by
     have:=congrArg (fun z:SRow (ZMod N)=>#z.1) h;dsimp only at this;omega
    have hqp:∀ r∈A_T,(r.1\C,r.2\C)≠(rC.1\C,rC.2\C)→ q∈r.1\C∧p∈r.2\C:=fun r hr hcg=>by
     have hrc:=hAT_sub hr;have ⟨hc1,hc2⟩:=(hn.1 T hTV).2 _ (Finset.mem_image_of_mem _ hrc) _ (Finset.mem_image_of_mem _ hhe) hcg
     constructor
     · rcases hc1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;dsimp only at z2;rw[hq,mem_singleton] at z2;exact z2 ▸ z1
     · rcases hc2 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;dsimp only at z1;rw[hp,mem_singleton] at z1;exact z1 ▸ z2
    have ⟨hq1,hp1⟩:=hqp r1 h1A hgb;have ⟨hq2,hp2⟩:=hqp r2 h2A haw
    rcases card_eq_one.mp (show #((r1.1\C).erase q)=1 by rw[card_erase_of_mem hq1,hip.1]) with ⟨u1,hu1⟩
    rcases card_eq_one.mp (show #((r1.2\C).erase p)=1 by rw[card_erase_of_mem hp1,hip.2]) with ⟨v1,hv1⟩
    rcases card_eq_one.mp (show #((r2.1\C).erase q)=1 by rw[card_erase_of_mem hq2,hiq.1]) with ⟨u2,hu2⟩
    rcases card_eq_one.mp (show #((r2.2\C).erase p)=1 by rw[card_erase_of_mem hp2,hiq.2]) with ⟨v2,hv2⟩
    have hs11: ∑ z∈r1.1\C,z=u1+q:=by rw[← Finset.add_sum_erase (r1.1\C) (fun z=>z) hq1,hu1,sum_singleton,add_comm]
    have hs12: ∑ z∈r1.2\C,z=v1+p:=by rw[← Finset.add_sum_erase (r1.2\C) (fun z=>z) hp1,hv1,sum_singleton,add_comm]
    have hs21: ∑ z∈r2.1\C,z=u2+q:=by rw[← Finset.add_sum_erase (r2.1\C) (fun z=>z) hq2,hu2,sum_singleton,add_comm]
    have hs22: ∑ z∈r2.2\C,z=v2+p:=by rw[← Finset.add_sum_erase (r2.2\C) (fun z=>z) hp2,hv2,sum_singleton,add_comm]
    have hbr:u1 - v1=u2 - v2:=by linear_combination hAT_d r1 h1A - hAT_d r2 h2A - hs11+hs12+hs21 - hs22
    have hiw:=qme (hu1 ▸ Finset.mem_singleton_self u1);have hix:=qme (hv1 ▸ Finset.mem_singleton_self v1);have hiy:=qme (hu2 ▸ Finset.mem_singleton_self u2);have hiz:=qme (hv2 ▸ Finset.mem_singleton_self v2);have huv1:u1≠ v1:=fun h=>disjoint_left.mp (hsub r1 (mem_sdiff.mp (mem_filter.mp h1c).1).1).2.2
     (mem_sdiff.mp hiw).1 (h ▸ (mem_sdiff.mp hix).1)
    have ⟨eu,ev⟩:=z16 hA hinj
     (hEA ((hsub r1 (mem_sdiff.mp (mem_filter.mp h1c).1).1).1 (mem_sdiff.mp hiw).1))
     (hEA ((hsub r1 (mem_sdiff.mp (mem_filter.mp h1c).1).1).2.1 (mem_sdiff.mp hix).1))
     (hEA ((hsub r2 (mem_sdiff.mp (mem_filter.mp h2c).1).1).1 (mem_sdiff.mp hiy).1))
     (hEA ((hsub r2 (mem_sdiff.mp (mem_filter.mp h2c).1).1).2.1 (mem_sdiff.mp hiz).1))
     huv1 hbr
    exact hne (has T hTV h1c h2c (Prod.ext
     (by change r1.1\C=r2.1\C;rw[← insert_erase hq1,← insert_erase hq2,hu1,hu2,eu])
     (by change r1.2\C=r2.2\C;rw[← insert_erase hp1,← insert_erase hp2,hv1,hv2,ev])))
   refine ⟨hil,fun hA0=>?_⟩
   have hjb:∀ s∈(res T).erase (rC.1\C,rC.2\C),4≤#s.1+#s.2:=fun s hs=>by
    have h3:=hhh s hs
    by_contra hlt;have h3s:#s.1+#s.2=3:=by omega
    rcases mem_image.mp (qme hs) with ⟨r,hr,rfl⟩
    have:r∈mkB T:=(hdp T hTV r hr).mp h3s
    exact absurd (card_eq_zero.mp hB0) (Finset.nonempty_iff_ne_empty.mp ⟨r,this⟩)
   have hμ_le:μ T≤11 / 32:=by
    have hjd:∀ r∈comp T,#(r.1\C)=2→#(r.2\C)=2→
     ∑ z∈r.1\C,z - ∑ z∈r.2\C,z=δ - (∑ z∈T,z - ∑ z∈C\T,z):=fun r hr hp2 hq2=>by
     have hr4:#r.1=4:=(h22_class r hr hp2 hq2).resolve_left fun h=>
      absurd (card_eq_zero.mp hA0) (Finset.nonempty_iff_ne_empty.mp ⟨r,h⟩)
     have hsz:=haz T hTV r hr;have heq:=(hav r (mem_filter.mp hr).1).1
     have h1C':r.1∩C=T:=eq_of_subset_of_card_le (mem_filter.mp hr).2.1 (by have:=Finset.card_sdiff_add_card_inter r.1 C;omega)
     have h2C':r.2∩C=C\T:=eq_of_subset_of_card_le
      (fun z hz=>mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun h=>disjoint_left.mp (mem_filter.mp hr).2.2 (mem_inter.mp hz).1 h⟩)
      (by have:=Finset.card_sdiff_add_card_inter r.2 C;omega)
     have hd:=hbk r (mem_sdiff.mp (mem_filter.mp hr).1).1
     rwa [h1C',h2C'] at hd
    have hm:=z4a (hn.1 T hTV).1 (hn.1 T hTV).2 (Finset.mem_image_of_mem _ hhe) h11 hhh
     (fun x hx y hy p1 q1 p2 q2 p' q' hp' hq' e1 e2=>by
      have hp_e:p' =p:=Finset.singleton_injective (hp'.symm.trans hp);have hq_e:q' =q:=Finset.singleton_injective (hq'.symm.trans hq);subst hp_e;subst hq_e;rcases mem_image.mp (qme hx) with ⟨rx,hrx,rfl⟩;rcases mem_image.mp (qme hy) with ⟨ry,hry,rfl⟩;exact hhk (δ - (∑ z∈T,z - ∑ z∈C\T,z)) _ _ hx hy p1 q1 p2 q2 e1 e2
       (hjd rx hrx p1 q1) (hjd ry hry p2 q2))
    exact hm.2.1 hjb
   dsimp[w];linarith
 have hji:∀ (T:Finset (ZMod N)) (y x:ZMod N),T∈V→
  y∈({c,d}:Finset (ZMod N))→ x∈({a,b}:Finset (ZMod N))→ y∈T→ x∉T→
  mkA y x⊆comp T∧(∀ r∈mkA y x,#(r.1\C)=2∧#(r.2\C)=2∧ ∑ z∈r.1\C,z - ∑ z∈r.2\C,z=δ - (y - x)):=by
  intro T y x hTV _ _ hy hx;refine ⟨hcm y x T hTV hy hx,fun r hr=>?_⟩;have hf:=mem_filter.mp hr;have hf3:=mem_filter.mp hf.1;have hrF:=(mem_sdiff.mp hf3.1).1;have hq3:=(hbal r hrF).1.symm.trans hf3.2;have hc1:=Finset.card_sdiff_add_card_inter r.1 C;have hc2:=Finset.card_sdiff_add_card_inter r.2 C;rw[hf.2.1,card_singleton] at hc1;rw[hf.2.2,card_singleton] at hc2;have hd:=hbk r hrF;rw[hf.2.1,hf.2.2,sum_singleton,sum_singleton] at hd
  exact ⟨by omega,by omega,hd⟩
 have hjj:∀ (T:Finset (ZMod N)),T∈V→#T=2→∀ r∈comp T,#(r.1\C)=2→#(r.2\C)=2→
  #r.1=4∨(#r.1=3∧#(r.1∩C)=1∧#(r.2∩C)=1):=by
  intro T _ _ r hr hp2 hq2;have h3:=hav r (mem_filter.mp hr).1;have hc1:=Finset.card_sdiff_add_card_inter r.1 C;have hc2:=Finset.card_sdiff_add_card_inter r.2 C
  have h4_le:#(r.1∩C)+#(r.2∩C)≤4:=by
   have hd:=Disjoint.mono (inter_subset_left (s₁:=r.1) (s₂:=C)) (inter_subset_left (s₁:=r.2) (s₂:=C)) (hsub r (mem_sdiff.mp (mem_filter.mp hr).1).1).2.2;rw[← card_union_of_disjoint hd];exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hh.le
  by_cases h4:#r.1=4
  · exact Or.inl h4
  · right;have hcr:=hax r (mem_filter.mp hr).1
    have hdh:1≤#(r.1∩C):=by rcases hcr.1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;exact card_pos.mpr ⟨z,mem_inter.mpr ⟨z1,by simp[C] at z2 ⊢;tauto⟩⟩
    have hdi:1≤#(r.2∩C):=by rcases hcr.2 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;exact card_pos.mpr ⟨z,mem_inter.mpr ⟨z1,by simp[C] at z2 ⊢;tauto⟩⟩
    omega
 have hjk:∀ (T:Finset (ZMod N)) (y x:ZMod N),T∈V→#T=2→
  (T∩{c,d}={y})→((C\T)∩{a,b}={x})→
  ∀ r∈comp T,#(r.1\C)=2→#(r.2\C)=2→ r∈mkA y x∨#r.1=4:=by
  intro T y x hTV hT2 hTy hTx r hr hp2 hq2;rcases hjj T hTV hT2 r hr hp2 hq2 with h4 | ⟨h3,hp1,hq1⟩
  · exact Or.inr h4
  · left;have hcr:=hax r (mem_filter.mp hr).1;have hTC:=mem_powerset.mp (mem_filter.mp hTV).1
    have h1eq:r.1∩C={y}:=by
     rcases hcr.1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz
     have hzC:z∈C:=by simp[C] at z2 ⊢;tauto
     have hzy:z=y:=mem_singleton.mp (hTy ▸ mem_inter.mpr ⟨(mem_filter.mp hr).2.1 (mem_inter.mpr ⟨z1,hzC⟩),z2⟩)
     exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (hzy ▸ mem_inter.mpr ⟨z1,hzC⟩)) (by simp[hp1])).symm
    have h2eq:r.2∩C={x}:=by
     rcases hcr.2 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz
     have hzC:z∈C:=by simp[C] at z2 ⊢;tauto
     have hzCT:z∈C\T:=mem_sdiff.mpr ⟨hzC,fun h=>disjoint_left.mp (mem_filter.mp hr).2.2 z1 h⟩;have hzx:z=x:=mem_singleton.mp (hTx ▸ mem_inter.mpr ⟨hzCT,z2⟩)
     exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (hzx ▸ mem_inter.mpr ⟨z1,hzC⟩)) (by simp[hq1])).symm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hr).1,h3⟩,h1eq,h2eq⟩
 have hjp:∀ (T:Finset (ZMod N)) (y x:ZMod N),T∈V→#T=2→
  y∈({c,d}:Finset (ZMod N))→ x∈({a,b}:Finset (ZMod N))→ y∈T→ x∉T→
  (T∩{c,d}={y})→((C\T)∩{a,b}={x})→
  w T+(#(mkA y x)+#(mkB T):ℚ) / 2≤5 / 2+(if #(mkA y x)=3 then (1 / 2:ℚ) else 0)∧
  (1≤#(mkC T)→#(mkB T)=0→#(mkA y x)=0→ w T≤1)∧
  (#(mkC T)=0→#(mkB T)=0→#(mkA y x)=0→ w T≤0)∧
  (#(mkC T)=0→#(mkB T)=1→#(mkA y x)=0→ w T+(#(mkB T):ℚ) / 2≤1 / 2)∧
  (#(mkC T)=0→#(mkB T)=2→#(mkA y x)=0→ w T+(#(mkB T):ℚ) / 2≤2):=by
  intro T y x hTV hT2 hy hx hyT hxT hTy hTx;have hvb:=hen T hTV hT2;have hAc:=hji T y x hTV hy hx hyT hxT;have hjs:=hjk T y x hTV hT2 hTy hTx;have ha3:=hbx y x hy hx
  have hjt:∀ (h:#(mkB T)=2),#(mkA y x)≤1:=fun h=>by
   by_cases hC0:#(mkC T)=0
   · have h22:=(hvb.2.2.1 hC0 (by omega)).2.2.1 h
     have hjv:(mkA y x).image (fun r=>(r.1\C,r.2\C))⊆(res T).filter fun s=>#s.1=2∧#s.2=2:=by
      intro s hs;rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hAc.1 hr),(hAc.2 r hr).1,(hAc.2 r hr).2.1⟩
     have hc:=card_le_card hjv;rw[card_image_of_injOn (Set.InjOn.mono hAc.1 (has T hTV))] at hc;omega
   · have:=(hvb.2.2.2 (by omega)).1;omega
  refine ⟨?_,fun hC1 hB0 hA0=>((hvb.2.2.2 hC1).2.2 hB0 (mkA y x) hAc.1 (fun r hr=>⟨(hAc.2 r hr).1,(hAc.2 r hr).2.1⟩) hjs ⟨δ - (y - x),fun r hr=>(hAc.2 r hr).2.2⟩).2 hA0,
   fun hC0 hB0 hA0=>by have:=hvb.2.1 hC0 hB0 (mkA y x) hAc.1 (fun r hr=>⟨(hAc.2 r hr).1,(hAc.2 r hr).2.1⟩) hjs ⟨δ - (y - x),fun r hr=>(hAc.2 r hr).2.2⟩;rw[hA0] at this;simpa using this,
   fun hC0 hB1 hA0=>by have:=(hvb.2.2.1 hC0 (by omega)).2.1;rw[hB1] at this ⊢;push_cast at this ⊢;linarith,
   fun hC0 hB2 hA0=>by have:=(hvb.2.2.1 hC0 (by omega)).2.1;rw[hB2] at this ⊢;push_cast at this ⊢;linarith⟩
  by_cases hC0:#(mkC T)=0
  · by_cases hB0:#(mkB T)=0
    · have hw:=hvb.2.1 hC0 hB0 (mkA y x) hAc.1 (fun r hr=>⟨(hAc.2 r hr).1,(hAc.2 r hr).2.1⟩) hjs ⟨δ - (y - x),fun r hr=>(hAc.2 r hr).2.2⟩
      rw[hB0];push_cast;split_ifs with h3
      · rw[h3] at hw ⊢;push_cast at hw ⊢;linarith
      · have:#(mkA y x)≤2:=by omega
        have:(#(mkA y x):ℚ)≤2:=by exact_mod_cast this
        linarith
    · have hb:=hvb.2.2.1 hC0 (by omega)
      have h12:#(mkB T)=1∨#(mkB T)=2:=by omega
      rcases h12 with ht1 | ht2
      · rw[ht1] at hb ⊢;push_cast at hb ⊢;split_ifs with h3
        · rw[h3];push_cast;linarith
        · have:(#(mkA y x):ℚ)≤2:=by exact_mod_cast (by omega:#(mkA y x)≤2)
          linarith
      · have ha1:(#(mkA y x):ℚ)≤1:=by exact_mod_cast hjt ht2
        rw[ht2] at hb ⊢;push_cast at hb ⊢;split_ifs <;> linarith
  · have hc:=hvb.2.2.2 (by omega)
    by_cases hB0:#(mkB T)=0
    · have ha1:=(hc.2.2 hB0 (mkA y x) hAc.1 (fun r hr=>⟨(hAc.2 r hr).1,(hAc.2 r hr).2.1⟩) hjs ⟨δ - (y - x),fun r hr=>(hAc.2 r hr).2.2⟩).1
      have ha1q:(#(mkA y x):ℚ)≤1:=by exact_mod_cast ha1
      rw[hB0];push_cast;split_ifs <;> linarith
    · have hB1:#(mkB T)=1:=by omega
      have ha0:#(mkA y x)=0:=by
       have h0:=hc.2.1 hB1
       have hjv:(mkA y x).image (fun r=>(r.1\C,r.2\C))⊆(res T).filter fun s=>#s.1=2∧#s.2=2:=by
        intro s hs;rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hAc.1 hr),(hAc.2 r hr).1,(hAc.2 r hr).2.1⟩
       have hc':=card_le_card hjv;rw[card_image_of_injOn (Set.InjOn.mono hAc.1 (has T hTV)),h0] at hc';omega
      rw[hB1,ha0];push_cast;linarith [hvb.1]
 have hkb:T1∈V:=(hac T1).mpr (by simp)
 have hkc:T2∈V:=(hac T2).mpr (by simp)
 have hkd:T3∈V:=(hac T3).mpr (by simp)
 have hke:T4∈V:=(hac T4).mpr (by simp)
 have hcq:T0∈V:=(hac T0).mpr (by simp)
 have hkf:E12∈V:=(hac E12).mpr (by simp)
 have hE23V:E23∈V:=(hac E23).mpr (by simp)
 have hkg:E34∈V:=(hac E34).mpr (by simp)
 have hE41V:E41∈V:=(hac E41).mpr (by simp)
 have hc1:=hjp T1 c b hkb (Finset.card_pair hk.1) (by simp) (by simp) (by simp[T1]) (by simp[T1,hab.symm,hk.2.2.1])
  (by ext z;simp only[mem_inter,mem_insert,mem_singleton,T1];constructor
      · rintro ⟨h1,h2⟩;rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.symm.trans h2) hk.1
        · exact absurd (h1.symm.trans h2) hk.2.1
        · exact h1
        · exact absurd (h1.symm.trans h2) hcd
      · intro hz;exact ⟨Or.inr hz,Or.inl hz⟩)
  (by ext z;simp only[mem_inter,mem_sdiff,mem_insert,mem_singleton,C,T1];constructor
      · rintro ⟨⟨h1,hnt⟩,h2⟩;rcases h2 with h2 | h2
        · rcases h1 with h1 | h1 | h1 | h1
          · exact absurd (Or.inl h1) hnt
          · exact absurd (h1.symm.trans h2) hab.symm
          · exact absurd (h1.symm.trans h2) hk.1.symm
          · exact absurd (h1.symm.trans h2) hk.2.1.symm
        · rcases h1 with h1 | h1 | h1 | h1
          · exact absurd (h1.symm.trans h2) hab
          · exact h1
          · exact absurd (h1.symm.trans h2) hk.2.2.1.symm
          · exact absurd (h1.symm.trans h2) hk.2.2.2.symm
      · intro hz;exact ⟨⟨Or.inr (Or.inl hz),by rintro (h | h);exact hab.symm (hz.symm.trans h);exact hk.2.2.1 (hz.symm.trans h)⟩,Or.inr hz⟩)
 have hc2:=hjp T2 c a hkc (Finset.card_pair hk.2.2.1) (by simp) (by simp) (by simp[T2]) (by simp[T2,hab,hk.1])
  (by ext z;simp only[mem_inter,mem_insert,mem_singleton,T2];constructor
      · rintro ⟨h1,h2⟩;rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.symm.trans h2) hk.2.2.1
        · exact absurd (h1.symm.trans h2) hk.2.2.2
        · exact h1
        · exact absurd (h1.symm.trans h2) hcd
      · intro hz;exact ⟨Or.inr hz,Or.inl hz⟩)
  (by ext z;simp only[mem_inter,mem_sdiff,mem_insert,mem_singleton,C,T2];constructor
      · rintro ⟨⟨h1,hnt⟩,h2⟩;rcases h2 with h2 | h2
        · rcases h1 with h1 | h1 | h1 | h1
          · exact h1
          · exact absurd (h1.symm.trans h2) hab.symm
          · exact absurd (h1.symm.trans h2) hk.1.symm
          · exact absurd (h1.symm.trans h2) hk.2.1.symm
        · rcases h1 with h1 | h1 | h1 | h1
          · exact absurd (h1.symm.trans h2) hab
          · exact absurd (Or.inl h1) hnt
          · exact absurd (h1.symm.trans h2) hk.2.2.1.symm
          · exact absurd (h1.symm.trans h2) hk.2.2.2.symm
      · intro hz;exact ⟨⟨Or.inl hz,by rintro (h | h);exact hab (hz.symm.trans h);exact hk.1 (hz.symm.trans h)⟩,Or.inl hz⟩)
 have hc3:=hjp T3 d a hkd (Finset.card_pair hk.2.2.2) (by simp) (by simp) (by simp[T3]) (by simp[T3,hab,hk.2.1])
  (by ext z;simp only[mem_inter,mem_insert,mem_singleton,T3];constructor
      · rintro ⟨h1,h2⟩;rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.symm.trans h2) hk.2.2.1
        · exact absurd (h1.symm.trans h2) hk.2.2.2
        · exact absurd (h1.symm.trans h2) hcd.symm
        · exact h1
      · intro hz;exact ⟨Or.inr hz,Or.inr hz⟩)
  (by ext z;simp only[mem_inter,mem_sdiff,mem_insert,mem_singleton,C,T3];constructor
      · rintro ⟨⟨h1,hnt⟩,h2⟩;rcases h2 with h2 | h2
        · rcases h1 with h1 | h1 | h1 | h1
          · exact h1
          · exact absurd (h1.symm.trans h2) hab.symm
          · exact absurd (h1.symm.trans h2) hk.1.symm
          · exact absurd (h1.symm.trans h2) hk.2.1.symm
        · rcases h1 with h1 | h1 | h1 | h1
          · exact absurd (h1.symm.trans h2) hab
          · exact absurd (Or.inl h1) hnt
          · exact absurd (h1.symm.trans h2) hk.2.2.1.symm
          · exact absurd (h1.symm.trans h2) hk.2.2.2.symm
      · intro hz;exact ⟨⟨Or.inl hz,by rintro (h | h);exact hab (hz.symm.trans h);exact hk.2.1 (hz.symm.trans h)⟩,Or.inl hz⟩)
 have hc4:=hjp T4 d b hke (Finset.card_pair hk.2.1) (by simp) (by simp) (by simp[T4]) (by simp[T4,hab.symm,hk.2.2.2])
  (by ext z;simp only[mem_inter,mem_insert,mem_singleton,T4];constructor
      · rintro ⟨h1,h2⟩;rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.symm.trans h2) hk.1
        · exact absurd (h1.symm.trans h2) hk.2.1
        · exact absurd (h1.symm.trans h2) hcd.symm
        · exact h1
      · intro hz;exact ⟨Or.inr hz,Or.inr hz⟩)
  (by ext z;simp only[mem_inter,mem_sdiff,mem_insert,mem_singleton,C,T4];constructor
      · rintro ⟨⟨h1,hnt⟩,h2⟩;rcases h2 with h2 | h2
        · rcases h1 with h1 | h1 | h1 | h1
          · exact absurd (Or.inl h1) hnt
          · exact absurd (h1.symm.trans h2) hab.symm
          · exact absurd (h1.symm.trans h2) hk.1.symm
          · exact absurd (h1.symm.trans h2) hk.2.1.symm
        · rcases h1 with h1 | h1 | h1 | h1
          · exact absurd (h1.symm.trans h2) hab
          · exact h1
          · exact absurd (h1.symm.trans h2) hk.2.2.1.symm
          · exact absurd (h1.symm.trans h2) hk.2.2.2.symm
      · intro hz;exact ⟨⟨Or.inr (Or.inl hz),by rintro (h | h);exact hab.symm (hz.symm.trans h);exact hk.2.2.2 (hz.symm.trans h)⟩,Or.inr hz⟩)
 have hkh:=hen T0 hcq (Finset.card_pair hcd)
 let eps:Prop:=1≤#(mkC T0)∧t0=1
 have hki:w T0+(t0:ℚ) / 2≤2+(if eps then (1 / 2:ℚ) else 0)∧(eps→ a1=0∧a2=0∧a3=0∧a4=0):=by
  by_cases hC0:#(mkC T0)=0
  · have hkj:¬eps:=fun h=>by omega
    rw[if_neg hkj,add_zero];refine ⟨?_,fun h=>absurd h hkj⟩;by_cases hB0:t0=0
    · have h22_le:#((res T0).filter fun s=>#s.1=2∧#s.2=2)≥0:=Nat.zero_le _;rw[hB0];push_cast;linarith [hkh.1]
    · have hb:=hkh.2.2.1 hC0 (by omega)
      have:(t0:ℚ)≤2:=by exact_mod_cast hb.1
      linarith
  · have hc:=hkh.2.2.2 (by omega)
    by_cases hB0:t0=0
    · have hkj:¬eps:=fun h=>by omega
      rw[if_neg hkj,add_zero,hB0];push_cast;exact ⟨by linarith [hkh.1],fun h=>absurd h hkj⟩
    · have hB1:t0=1:=by have:=hc.1;omega
      have hkj:eps:=⟨by omega,hB1⟩
      rw[if_pos hkj,hB1];push_cast
      refine ⟨by linarith [hkh.1],fun _ => ?_⟩;have h0:=hc.2.1 hB1
      have hkk:∀ (y x:ZMod N),y∈({c,d}:Finset (ZMod N))→ x∈({a,b}:Finset (ZMod N))→ y∈T0→ x∉T0→#(mkA y x)=0:=by
       intro y x hy hx hyT hxT;have hAc:=hji T0 y x hcq hy hx hyT hxT
       have hjv:(mkA y x).image (fun r=>(r.1\C,r.2\C))⊆(res T0).filter fun s=>#s.1=2∧#s.2=2:=by
        intro s hs;rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hAc.1 hr),(hAc.2 r hr).1,(hAc.2 r hr).2.1⟩
       have hc':=card_le_card hjv;rw[card_image_of_injOn (Set.InjOn.mono hAc.1 (has T0 hcq)),h0] at hc';omega
      exact ⟨hkk c b (by simp) (by simp) (by simp[T0]) (by simp[T0,hk.2.2.1,hk.2.2.2]),
       hkk c a (by simp) (by simp) (by simp[T0]) (by simp[T0,hk.1,hk.2.1]),
       hkk d a (by simp) (by simp) (by simp[T0]) (by simp[T0,hk.1,hk.2.1]),
       hkk d b (by simp) (by simp) (by simp[T0]) (by simp[T0,hk.2.2.1,hk.2.2.2])⟩
 have hkl:∀ (E_t Ti Tj:Finset (ZMod N)) (y y' x1 x2:ZMod N),
  E_t={y}→ C={x1,x2,y,y'}→ E_t∈V→ Ti∈V→ Tj∈V→
  y∈({c,d}:Finset (ZMod N))→ x1∈({a,b}:Finset (ZMod N))→ x2∈({a,b}:Finset (ZMod N))→
  x1≠ x2→ y≠ y' → y∈Ti→ x2∉Ti→ y∈Tj→ x1∉Tj→
  Ti={x1,y}→ Tj={x2,y}→
  #(mkB E_t)≤3∧
  w E_t≤(min #(mkA y x2) #(mkA y x1):ℚ) / 2+(#(mkB E_t):ℚ) / 2+(if #(mkB E_t)=3 then (1 / 2:ℚ) else 0)∧
  (#(mkB E_t)=1→#(mkA y x2)=0→#(mkA y x1)=0→ w E_t≤0)∧
  (#(mkB E_t)=3→#(mkA y x2)=0∧#(mkA y x1)=0∧#(mkC Ti)=0∧#(mkC Tj)=0∧
   1≤#(mkB Ti)∧1≤#(mkB Tj)∧
   w Ti+(#(mkB Ti):ℚ) / 2≤1 / 2∧w Tj+(#(mkB Tj):ℚ) / 2≤1 / 2):=by
  intro E_t Ti Tj y y' x1 x2 hEe hC_perm hEV hTiV hTjV hy hx1 hx2 hhb hyy' hyTi hx2Ti hyTj hx1Tj hTi_eq hTj_eq
  have hE1:#E_t=1:=by rw[hEe,card_singleton]
  have hres_ne1:∀ s∈res E_t,s.1.Nonempty∧s.2.Nonempty∨s.1=∅∨s.2=∅:=fun s hs=>by
   by_cases h1:s.1=∅;exact Or.inr (Or.inl h1)
   by_cases h2:s.2=∅;exact Or.inr (Or.inr h2)
   exact Or.inl ⟨Finset.nonempty_iff_ne_empty.mpr h1,Finset.nonempty_iff_ne_empty.mpr h2⟩
  have hkm:(∃ s0∈res E_t,s0.1=∅∨s0.2=∅)→μ E_t≤1 / 4∧w E_t≤-2∧#(mkB E_t)=0:=by
   rintro ⟨s0,hs0,he⟩
   have hdv:=z3d (hn.1 E_t hEV).2 hs0 he;rcases mem_image.mp hs0 with ⟨r,hr,rfl⟩;have h2:=(hbj E_t hEV r hr).1;have hdv:res E_t={(r.1\C,r.2\C)}:=hdv
   have hμ:μ E_t≤1 / 4:=by
    change ∑ s∈res E_t,z5 s≤1 / 4;rw[hdv,sum_singleton]
    exact z3f (k:=2) (by dsimp only;omega)
   have hB0:#(mkB E_t)=0:=by
    rw[card_eq_zero,eq_empty_iff_forall_notMem];intro r' hr';have hrc:=(mem_filter.mp hr').1;have hm:(r'.1\C,r'.2\C)∈res E_t:=Finset.mem_image_of_mem (fun u:SRow (ZMod N)=>(u.1\C,u.2\C)) hrc;rw[hdv,mem_singleton] at hm;have h3:=(hdp E_t hEV r' hrc).mpr hr';have hsz:=haz E_t hEV r' hrc
    have h1':#(r'.1∩C)=1:=by
     have:=hax r' (mem_filter.mp hrc).1
     have hp:1≤#(r'.1∩C):=by
      rcases this.1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;simp only[mem_insert,mem_singleton] at z2
      exact card_pos.mpr ⟨z,mem_inter.mpr ⟨z1,by rcases z2 with rfl | rfl <;> simp[C]⟩⟩
     omega
    have hc1:=Finset.card_sdiff_add_card_inter r'.1 C;have hc2:=Finset.card_sdiff_add_card_inter r'.2 C;have h3r:=(mem_filter.mp hr').2.1;have heqr:=(hav r' (mem_filter.mp hrc).1).1
    have he':#(r'.1\C)=0∨#(r'.2\C)=0:=by
     rw[← hm] at he;dsimp only at he;rcases he with h | h;exact Or.inl (by rw[h,card_empty]);exact Or.inr (by rw[h,card_empty])
    omega
   exact ⟨hμ,by dsimp[w];linarith,hB0⟩
  have hkp:∀ r∈mkB E_t,r.1∩C={y}∧#(r.2∩C)=2∧#(r.1\C)=2∧#(r.2\C)=1:=by
   intro r hr;have hf:=mem_filter.mp hr;have hc:=mem_filter.mp hf.1;have hsz:=haz E_t hEV r hf.1;have hcr:=hax r hc.1
   have hdh:1≤#(r.1∩C):=by
    rcases hcr.1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;simp only[mem_insert,mem_singleton] at z2
    exact card_pos.mpr ⟨z,mem_inter.mpr ⟨z1,by rcases z2 with rfl | rfl <;> simp[C]⟩⟩
   have h1C:r.1∩C={y}:=eq_of_subset_of_card_le (by rw[← hEe];exact hc.2.1) (by rw[card_singleton];exact hdh)
   have h1c:#(r.1∩C)=1:=by rw[h1C,card_singleton]
   have h2c:#(r.2∩C)=2:=by omega
   have heq:=(hav r hc.1).1;have hc1:=Finset.card_sdiff_add_card_inter r.1 C;have hc2:=Finset.card_sdiff_add_card_inter r.2 C
   exact ⟨h1C,h2c,by omega,by omega⟩
  have hkq:#(mkB E_t)≤3:=by
   have hst:=z46
    (fun s hs=>⟨subset_union_left,subset_union_right,((hn.1 E_t hEV).1 s hs).2.2⟩)
    (hn.1 E_t hEV).2 (Finset.image_subset_image (filter_subset _ _))
    (fun s hs=>by rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact ⟨(hkp r hr).2.2.1,(hkp r hr).2.2.2⟩)
   rw[← card_image_of_injOn (Set.InjOn.mono (filter_subset _ _) (has E_t hEV))];exact hst.2.2
  have hks:∀ r∈comp E_t,#(r.1\C)=2→#(r.2\C)=2→ r∈mkA y x2∨r∈mkA y x1:=by
   intro r hr hp2 hq2;have hsz:=haz E_t hEV r hr;have hcr:=hax r (mem_filter.mp hr).1
   have hdh:1≤#(r.1∩C):=by
    rcases hcr.1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;simp only[mem_insert,mem_singleton] at z2
    exact card_pos.mpr ⟨z,mem_inter.mpr ⟨z1,by rcases z2 with rfl | rfl <;> simp[C]⟩⟩
   have h1C:r.1∩C={y}:=eq_of_subset_of_card_le (by rw[← hEe];exact (mem_filter.mp hr).2.1) (by rw[card_singleton];exact hdh)
   have heq:=(hav r (mem_filter.mp hr).1).1;have hc1:=Finset.card_sdiff_add_card_inter r.1 C;have hc2:=Finset.card_sdiff_add_card_inter r.2 C
   have hr3:#r.1=3:=by rw[h1C,card_singleton] at hc1;omega
   have hq1:#(r.2∩C)=1:=by omega
   rcases hcr.2 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz
   have hzC:z∈C:=by simp only[mem_insert,mem_singleton] at z2;rcases z2 with rfl | rfl <;> simp[C]
   have h2C:r.2∩C={z}:=(eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨z1,hzC⟩)) (by simp[hq1])).symm
   have hz_x:z=x1∨z=x2:=by
    have h':z∈({a,b}:Finset (ZMod N)):=z2
    have hkv:x1=a∨x1=b:=by simpa using hx1
    have hkw:x2=a∨x2=b:=by simpa using hx2
    rcases hkv with rfl | rfl <;> rcases hkw with rfl | rfl
    · exact absurd rfl hhb
    · simpa using h'
    · simpa[or_comm] using h'
    · exact absurd rfl hhb
   rcases hz_x with rfl | rfl
   · exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hr).1,hr3⟩,h1C,h2C⟩)
   · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hr).1,hr3⟩,h1C,h2C⟩)
  have hkx:∀ r∈comp E_t,r∉mkB E_t→(r.1\C).Nonempty→(r.2\C).Nonempty→4≤#(r.1\C)+#(r.2\C):=by
   intro r hr hnr hgb haw;have h2:=(hbj E_t hEV r hr).1;have hft:#(r.1\C)+#(r.2\C)≠3:=fun h3=>hnr ((hdp E_t hEV r hr).mp h3)
   have hne2':#(r.1\C)+#(r.2\C)≠2:=fun h2s=>by
    rcases (hdq E_t hEV r hr).mp h2s with hC' | ⟨h3,h4,_⟩
    · have:=haz E_t hEV r hr;have:=(mem_filter.mp hC').2.2.1;omega
    · have hc1:=Finset.card_sdiff_add_card_inter r.1 C;have hc2:=Finset.card_sdiff_add_card_inter r.2 C;have heq:=(hav r (mem_filter.mp hr).1).1;have h1p:=card_pos.mpr hgb;have h2p:=card_pos.mpr haw;omega
   omega
  have hky:∀ r∈comp E_t,#(r.1\C)=3→#(r.2\C)=1→
   ∑ z∈r.1\C,z - ∑ z∈r.2\C,z=δ - (y - ∑ z∈C\{y},z):=by
   intro r hr hp3 hq1;have hsz:=haz E_t hEV r hr;have hcr:=hax r (mem_filter.mp hr).1
   have hdh:1≤#(r.1∩C):=by
    rcases hcr.1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;simp only[mem_insert,mem_singleton] at z2
    exact card_pos.mpr ⟨z,mem_inter.mpr ⟨z1,by rcases z2 with rfl | rfl <;> simp[C]⟩⟩
   have h1C:r.1∩C={y}:=eq_of_subset_of_card_le (by rw[← hEe];exact (mem_filter.mp hr).2.1) (by rw[card_singleton];exact hdh)
   have hc1:=Finset.card_sdiff_add_card_inter r.1 C;have hc2:=Finset.card_sdiff_add_card_inter r.2 C;have heq:=(hav r (mem_filter.mp hr).1).1
   have hbe:r.2∩C⊆C\{y}:=fun z hz=>mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun h=>disjoint_left.mp (mem_filter.mp hr).2.2 (mem_inter.mp hz).1 (by rw[hEe];exact h)⟩
   have hyC:y∈C:=by rw[hC_perm];simp
   have hCs:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hyC);rw[card_singleton] at hCs
   have h2C:r.2∩C=C\{y}:=eq_of_subset_of_card_le hbe (by rw[h1C,card_singleton] at hc1;omega)
   have hd:=hbk r (mem_sdiff.mp (mem_filter.mp hr).1).1
   rwa [h1C,h2C,sum_singleton] at hd
  refine ⟨hkq,?_,?_,?_⟩
  ·
   by_cases hpq:∃ s0∈res E_t,s0.1=∅∨s0.2=∅
   · have ⟨_,hw,hB0⟩:=hkm hpq
     rw[hB0];simp only[Nat.cast_zero,zero_div,add_zero];rw[if_neg (by decide:¬(0:ℕ)=3)]
     linarith [show (0:ℚ)≤(min #(mkA y x2) #(mkA y x1):ℚ) / 2 from div_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)]
   · push Not at hpq
     have hla:∀ s∈res E_t,s.1.Nonempty∧s.2.Nonempty:=fun s hs=>⟨hpq s hs |>.1,hpq s hs |>.2⟩;by_cases hB0:#(mkB E_t)=0
     ·
      have hlb:=hji E_t y x2 hEV hy hx2 (by rw[hEe];simp) (by
       rw[hEe,mem_singleton];intro h
       have hkw:x2=a∨x2=b:=by simpa using hx2
       have hy':y=c∨y=d:=by simpa using hy
       rcases hkw with rfl | rfl <;> rcases hy' with rfl | rfl
       · exact hk.1 h
       · exact hk.2.1 h
       · exact hk.2.2.1 h
       · exact hk.2.2.2 h)
      have hld:=hji E_t y x1 hEV hy hx1 (by rw[hEe];simp) (by
       rw[hEe,mem_singleton];intro h
       have hkv:x1=a∨x1=b:=by simpa using hx1
       have hy':y=c∨y=d:=by simpa using hy
       rcases hkv with rfl | rfl <;> rcases hy' with rfl | rfl
       · exact hk.1 h
       · exact hk.2.1 h
       · exact hk.2.2.1 h
       · exact hk.2.2.2 h)
      have hfr:∀ s∈res E_t,(#s.1=2∧#s.2=2)∨3≤#s.1∨3≤#s.2:=fun s hs=>by
       rcases mem_image.mp hs with ⟨r,hr,rfl⟩
       have h4:=hkx r hr (by rw[card_eq_zero.mp hB0];simp) (hla _ hs).1 (hla _ hs).2
       dsimp only;by_cases h22:#(r.1\C)=2∧#(r.2\C)=2
       · exact Or.inl h22
       · by_cases h3p:3≤#(r.1\C)
         · exact Or.inr (Or.inl h3p)
         · by_cases h3q:3≤#(r.2\C)
           · exact Or.inr (Or.inr h3q)
           · exact absurd ⟨by omega,by omega⟩ h22
      let I1:=(mkA y x2).image fun r=>(r.1\C,r.2\C)
      let I2:=(mkA y x1).image fun r=>(r.1\C,r.2\C)
      have hlf:#I1=#(mkA y x2):=card_image_of_injOn (Set.InjOn.mono hlb.1 (has E_t hEV));have hlg:#I2=#(mkA y x1):=card_image_of_injOn (Set.InjOn.mono hld.1 (has E_t hEV))
      have hlh:Disjoint I1 I2:=disjoint_left.mpr fun s h1 h2=>by
       rcases mem_image.mp h1 with ⟨r1,hr1,rfl⟩;rcases mem_image.mp h2 with ⟨r2,hr2,he⟩;have hhj:=has E_t hEV (hlb.1 hr1) (hld.1 hr2) he.symm;exact disjoint_left.mp (hco y x2 y x1 (Or.inr hhb.symm)) hr1 (hhj ▸ hr2)
      have hli:I1∪I2⊆res E_t:=union_subset (Finset.image_subset_image hlb.1) (Finset.image_subset_image hld.1)
      have hlj:∀ s∈res E_t,(#s.1=2∧#s.2=2)↔s∈I1∪I2:=fun s hs=>by
       constructor
       · rintro ⟨hp2,hq2⟩;rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact (hks r hr hp2 hq2).elim (fun h=>Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)) (fun h=>Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
       · intro hm;rcases mem_union.mp hm with h1 | h2
         · rcases mem_image.mp h1 with ⟨r,hr,rfl⟩;exact ⟨(hlb.2 r hr).1,(hlb.2 r hr).2.1⟩
         · rcases mem_image.mp h2 with ⟨r,hr,rfl⟩;exact ⟨(hld.2 r hr).1,(hld.2 r hr).2.1⟩
      have hμ_le:μ E_t≤5 / 16+(min #(mkA y x2) #(mkA y x1):ℚ) / 64:=by
       by_cases hle:#(mkA y x2)≤#(mkA y x1)
       · have hb:=z37 hN (sdiff_subset.trans hEA) hA hinj (hn.1 E_t hEV).1 (hn.1 E_t hEV).2 hla hfr
          hlh.symm (by rwa [union_comm]) (fun s hs=>by rw[union_comm];exact hlj s hs)
          (fun s hs=>by rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact hld.2 r hr)
          (fun s hs=>by rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact hlb.2 r hr)
         change μ E_t≤5 / 16+(#I1:ℚ) / 64 at hb;rw[hlf] at hb;rw[min_eq_left (Nat.cast_le.mpr hle)];exact hb
       · have hb:=z37 hN (sdiff_subset.trans hEA) hA hinj (hn.1 E_t hEV).1 (hn.1 E_t hEV).2 hla hfr
          hlh hli hlj
          (fun s hs=>by rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact hlb.2 r hr)
          (fun s hs=>by rcases mem_image.mp hs with ⟨r,hr,rfl⟩;exact hld.2 r hr)
         change μ E_t≤5 / 16+(#I2:ℚ) / 64 at hb;rw[hlg] at hb;rw[min_eq_right (Nat.cast_le.mpr (le_of_not_ge hle))];exact hb
      rw[hB0];push_cast;dsimp[w];linarith
     · have hlk:#(mkB E_t)=1∨#(mkB E_t)=2∨#(mkB E_t)=3:=by omega
       rcases hlk with hu1 | hu2 | hu3
       · rcases card_eq_one.mp hu1 with ⟨r1,hr1_eq⟩
         have hgk:r1∈mkB E_t:=by rw[hr1_eq];simp
         have hμ:=z48 (hn.1 E_t hEV).1 (hn.1 E_t hEV).2
          (fun s hs=>⟨(hla s hs).1,(hla s hs).2,by
           rcases mem_image.mp hs with ⟨r,hr,rfl⟩;have h2g:=(hbj E_t hEV r hr).1
           by_contra hlt;dsimp only at hlt
           rcases (hdq E_t hEV r hr).mp (by omega) with hC' | ⟨h3,h4,_⟩
           · have:=haz E_t hEV r hr;have:=(mem_filter.mp hC').2.2.1;omega
           · have hc1:=Finset.card_sdiff_add_card_inter r.1 C;have hc2:=Finset.card_sdiff_add_card_inter r.2 C;have heq:=(hav r (mem_filter.mp hr).1).1;have h1p:=card_pos.mpr (hla _ hs).1;have h2p:=card_pos.mpr (hla _ hs).2;dsimp only at h1p h2p;omega⟩)
          (Finset.mem_image_of_mem _ (mem_filter.mp hgk).1) ⟨(hkp r1 hgk).2.2.1,(hkp r1 hgk).2.2.2⟩
          (fun s hs=>by
           have ⟨hns,hsm⟩:=mem_erase.mp hs;rcases mem_image.mp hsm with ⟨r,hr,rfl⟩
           exact hkx r hr (fun h=>by rw[hr1_eq,mem_singleton] at h;exact hns (by rw[h])) (hla _ hsm).1 (hla _ hsm).2)
         rw[hu1];push_cast;linarith [show (0:ℚ)≤(min #(mkA y x2) #(mkA y x1):ℚ) / 2 from div_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num),show w E_t≤0 by dsimp[w];linarith]
       · rcases card_eq_two.mp hu2 with ⟨r1,r2,hds,hBeq⟩
         have hgk:r1∈mkB E_t:=by rw[hBeq];simp
         have hgo:r2∈mkB E_t:=by rw[hBeq];simp
         have hμ:=(z49 (hn.1 E_t hEV).1 (hn.1 E_t hEV).2
          (Finset.mem_image_of_mem _ (mem_filter.mp hgk).1) (Finset.mem_image_of_mem _ (mem_filter.mp hgo).1)
          (fun he=>hds (has E_t hEV (mem_filter.mp hgk).1 (mem_filter.mp hgo).1 he))
          ⟨(hkp r1 hgk).2.2.1,(hkp r1 hgk).2.2.2⟩ ⟨(hkp r2 hgo).2.2.1,(hkp r2 hgo).2.2.2⟩
          (fun s hs=>by have ⟨hsm,hns⟩:=mem_sdiff.mp hs;rcases mem_image.mp hsm with ⟨r,hr,rfl⟩;exact hkx r hr (fun h=>hns (by rw[hBeq] at h;simp at h;rcases h with rfl | rfl <;> simp)) (hla _ hsm).1 (hla _ hsm).2)
          (fun s1 h1 s2 h2 p1 q1 p2 q2 y1 y2 hy1 hy2 e1 e2=>by
           have ⟨h1m,h1n⟩:=mem_sdiff.mp h1;have ⟨h2m,h2n⟩:=mem_sdiff.mp h2;rcases mem_image.mp h1m with ⟨ra,hra,rfl⟩;rcases mem_image.mp h2m with ⟨rb,hrb,rfl⟩;have hda:=hky ra hra p1 q1;have hdb:=hky rb hrb p2 q2
           have hlo:=z45 (hn.1 E_t hEV).2 (Finset.mem_image_of_mem _ (mem_filter.mp hgk).1) hy1 h1m (fun h=>h1n (by simp[h]))
           have hlp:=z45 (hn.1 E_t hEV).2 (Finset.mem_image_of_mem _ (mem_filter.mp hgk).1) hy1 h2m (fun h=>h2n (by simp[h]))
           have hlq:=z45 (hn.1 E_t hEV).2 (Finset.mem_image_of_mem _ (mem_filter.mp hgo).1) hy2 h1m (fun h=>h1n (by simp[h]))
           have hlr:=z45 (hn.1 E_t hEV).2 (Finset.mem_image_of_mem _ (mem_filter.mp hgo).1) hy2 h2m (fun h=>h2n (by simp[h]))
           have hgy:y1≠ y2:=fun he=>by
            have hm:=z45 (hn.1 E_t hEV).2 (Finset.mem_image_of_mem _ (mem_filter.mp hgo).1) hy2 (Finset.mem_image_of_mem _ (mem_filter.mp hgk).1) (fun e=>hds (has E_t hEV (mem_filter.mp hgk).1 (mem_filter.mp hgo).1 e));exact disjoint_left.mp ((hn.1 E_t hEV).1 _ (Finset.mem_image_of_mem _ (mem_filter.mp hgk).1)).2.2 hm (he ▸ hy1 ▸ Finset.mem_singleton_self y1)
           have hhr: ∑ z∈ra.1\C,z= ∑ z∈(ra.1\C)\{y1,y2},z+(y1+y2):=by
            rw[← Finset.sum_sdiff (show ({y1,y2}:Finset (ZMod N))⊆ra.1\C by intro z hz;simp at hz;exact hz.elim (· ▸ hlo) (· ▸ hlq)),sum_pair hgy]
           have hht: ∑ z∈rb.1\C,z= ∑ z∈(rb.1\C)\{y1,y2},z+(y1+y2):=by
            rw[← Finset.sum_sdiff (show ({y1,y2}:Finset (ZMod N))⊆rb.1\C by intro z hz;simp at hz;exact hz.elim (· ▸ hlp) (· ▸ hlr)),sum_pair hgy]
           dsimp only at e1 e2
           have hls:2* ∑ z∈rb.2\C,z=2* ∑ z∈ra.2\C,z:=by rw[e1] at hhr;rw[← e2] at hht;linear_combination hda - hdb - hhr+hht
           rcases card_eq_one.mp q2 with ⟨u,hu⟩;rcases card_eq_one.mp q1 with ⟨v,hv⟩;change rb.2\C={u} at hu;change ra.2\C={v} at hv;rw[hu,hv,sum_singleton,sum_singleton] at hls;have huv:=hinj (hEA ((hsub rb (mem_sdiff.mp (mem_filter.mp hrb).1).1).2.1 (mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)).1))
            (hEA ((hsub ra (mem_sdiff.mp (mem_filter.mp hra).1).1).2.1 (mem_sdiff.mp (hv ▸ Finset.mem_singleton_self v)).1)) hls
           have hmu:u∈(ra.1\C)\{y1,y2}:=by rw[e1,hu];simp
           exact disjoint_left.mp (hsub ra (mem_sdiff.mp (mem_filter.mp hra).1).1).2.2
            (mem_sdiff.mp (mem_sdiff.mp hmu).1).1 (huv ▸ (mem_sdiff.mp (hv ▸ Finset.mem_singleton_self v)).1))).1
         rw[hu2];push_cast;linarith [show (0:ℚ)≤(min #(mkA y x2) #(mkA y x1):ℚ) / 2 from div_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num),show w E_t≤1 by dsimp[w];linarith]
       · have hμ:μ E_t≤3 / 8:=z2c (hn.1 E_t hEV).1
          (fun s hs=>⟨(hla s hs).1,(hla s hs).2,by
           rcases mem_image.mp hs with ⟨r,hr,rfl⟩;have h2g:=(hbj E_t hEV r hr).1
           by_contra hlt;dsimp only at hlt
           rcases (hdq E_t hEV r hr).mp (by omega) with hC' | ⟨h3,h4,_⟩
           · have:=haz E_t hEV r hr;have:=(mem_filter.mp hC').2.2.1;omega
           · have hc1:=Finset.card_sdiff_add_card_inter r.1 C;have hc2:=Finset.card_sdiff_add_card_inter r.2 C;have heq:=(hav r (mem_filter.mp hr).1).1;have h1p:=card_pos.mpr (hla _ hs).1;have h2p:=card_pos.mpr (hla _ hs).2;dsimp only at h1p h2p;omega⟩)
          (hn.1 E_t hEV).2
         rw[hu3];push_cast;dsimp[w];linarith [show (0:ℚ)≤(min #(mkA y x2) #(mkA y x1):ℚ) / 2 from div_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)]
  ·
   intro hu1 _ _;by_cases hpq:∃ s0∈res E_t,s0.1=∅∨s0.2=∅
   · exact (hkm hpq).2.1.trans (by norm_num)
   · push Not at hpq
     rcases card_eq_one.mp hu1 with ⟨r1,hr1_eq⟩
     have hgk:r1∈mkB E_t:=by rw[hr1_eq];simp
     have hμ:=z48 (hn.1 E_t hEV).1 (hn.1 E_t hEV).2
      (fun s hs=>⟨(hpq s hs).1,(hpq s hs).2,by
       rcases mem_image.mp hs with ⟨r,hr,rfl⟩;have h2g:=(hbj E_t hEV r hr).1
       by_contra hlt;dsimp only at hlt
       rcases (hdq E_t hEV r hr).mp (by omega) with hC' | ⟨h3,h4,_⟩
       · have:=haz E_t hEV r hr;have:=(mem_filter.mp hC').2.2.1;omega
       · have hc1:=Finset.card_sdiff_add_card_inter r.1 C;have hc2:=Finset.card_sdiff_add_card_inter r.2 C;have heq:=(hav r (mem_filter.mp hr).1).1;have h1p:=card_pos.mpr (hpq _ hs).1;have h2p:=card_pos.mpr (hpq _ hs).2;dsimp only at h1p h2p;omega⟩)
      (Finset.mem_image_of_mem _ (mem_filter.mp hgk).1) ⟨(hkp r1 hgk).2.2.1,(hkp r1 hgk).2.2.2⟩
      (fun s hs=>by
       have ⟨hns,hsm⟩:=mem_erase.mp hs;rcases mem_image.mp hsm with ⟨r,hr,rfl⟩
       exact hkx r hr (fun h=>by rw[hr1_eq,mem_singleton] at h;exact hns (by rw[h])) (hpq _ hsm).1 (hpq _ hsm).2)
     dsimp[w];linarith
  ·
   intro hu3;rcases Finset.card_eq_three.mp hu3 with ⟨r1,r2,r3,h12,h13,h23,hBeq⟩
   have h1B:r1∈mkB E_t:=by rw[hBeq];simp
   have h2B:r2∈mkB E_t:=by rw[hBeq];simp
   have h3B:r3∈mkB E_t:=by rw[hBeq];simp
   have h1c:=(mem_filter.mp h1B).1;have h2c:=(mem_filter.mp h2B).1;have h3c:=(mem_filter.mp h3B).1;have h1F:=(mem_sdiff.mp (mem_filter.mp h1c).1).1;have h2F:=(mem_sdiff.mp (mem_filter.mp h2c).1).1;have h3F:=(mem_sdiff.mp (mem_filter.mp h3c).1).1;have hfd:(r1.1\C,r1.2\C)≠(r2.1\C,r2.2\C):=fun h=>h12 (has E_t hEV h1c h2c h);have hfe:(r1.1\C,r1.2\C)≠(r3.1\C,r3.2\C):=fun h=>h13 (has E_t hEV h1c h3c h);have hff:(r2.1\C,r2.2\C)≠(r3.1\C,r3.2\C):=fun h=>h23 (has E_t hEV h2c h3c h);have hfa:z4 ({(r1.1\C,r1.2\C),(r2.1\C,r2.2\C),(r3.1\C,r3.2\C)}:Finset (SRow (ZMod N))):=
    fun u hu v hv hnr=>(hn.1 E_t hEV).2 u (by simp at hu;rcases hu with rfl | rfl | rfl;exact Finset.mem_image_of_mem _ h1c;exact Finset.mem_image_of_mem _ h2c;exact Finset.mem_image_of_mem _ h3c)
     v (by simp at hv;rcases hv with rfl | rfl | rfl;exact Finset.mem_image_of_mem _ h1c;exact Finset.mem_image_of_mem _ h2c;exact Finset.mem_image_of_mem _ h3c) hnr
   have hfb:∀ s∈({(r1.1\C,r1.2\C),(r2.1\C,r2.2\C),(r3.1\C,r3.2\C)}:Finset (SRow (ZMod N))),
    s.1⊆E\C∧s.2⊆E\C∧Disjoint s.1 s.2:=fun s hs=>
    (hn.1 E_t hEV).1 s (by simp at hs;rcases hs with rfl | rfl | rfl;exact Finset.mem_image_of_mem _ h1c;exact Finset.mem_image_of_mem _ h2c;exact Finset.mem_image_of_mem _ h3c)
   have hfc:∀ s∈({(r1.1\C,r1.2\C),(r2.1\C,r2.2\C),(r3.1\C,r3.2\C)}:Finset (SRow (ZMod N))),#s.1=2∧#s.2=1:=fun s hs=>by
    simp at hs;rcases hs with rfl | rfl | rfl
    · exact ⟨(hkp r1 h1B).2.2.1,(hkp r1 h1B).2.2.2⟩
    · exact ⟨(hkp r2 h2B).2.2.1,(hkp r2 h2B).2.2.2⟩
    · exact ⟨(hkp r3 h3B).2.2.1,(hkp r3 h3B).2.2.2⟩
   have hd12:=z47 (sdiff_subset.trans hEA) hinj hfb hfa hfc hfd hfe hff;have hlx:({(r1.1\C,r1.2\C),(r3.1\C,r3.2\C),(r2.1\C,r2.2\C)}:Finset (SRow (ZMod N)))⊆
    {(r1.1\C,r1.2\C),(r2.1\C,r2.2\C),(r3.1\C,r3.2\C)}:=by
    intro z hz;simp only[mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl | rfl | rfl;exact Or.inl rfl;exact Or.inr (Or.inr rfl);exact Or.inr (Or.inl rfl)
   have hd13:=z47 (sdiff_subset.trans hEA) hinj
    (fun s hs=>hfb s (hlx hs)) (z50 hfa hlx)
    (fun s hs=>hfc s (hlx hs)) hfe hfd hff.symm
   have hlz:({(r2.1\C,r2.2\C),(r3.1\C,r3.2\C),(r1.1\C,r1.2\C)}:Finset (SRow (ZMod N)))⊆
    {(r1.1\C,r1.2\C),(r2.1\C,r2.2\C),(r3.1\C,r3.2\C)}:=by
    intro z hz;simp only[mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl | rfl | rfl;exact Or.inr (Or.inl rfl);exact Or.inr (Or.inr rfl);exact Or.inl rfl
   have hd23:=z47 (sdiff_subset.trans hEA) hinj
    (fun s hs=>hfb s (hlz hs)) (z50 hfa hlz)
    (fun s hs=>hfc s (hlz hs)) hff hfd.symm hfe.symm
   have hmb:r1.2∩C≠ r2.2∩C∧r1.2∩C≠ r3.2∩C∧r2.2∩C≠ r3.2∩C:=by
    have hch:∀ ra rb,ra∈mkB E_t→ rb∈mkB E_t→ ra.2∩C=rb.2∩C→
     ∑ z∈ra.1\C,z - ∑ z∈ra.2\C,z= ∑ z∈rb.1\C,z - ∑ z∈rb.2\C,z:=fun ra rb ha hb he=>by
     have d1:=hbk ra (mem_sdiff.mp (mem_filter.mp (mem_filter.mp ha).1).1).1;have d2:=hbk rb (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hb).1).1).1;rw[(hkp ra ha).1,he] at d1;rw[(hkp rb hb).1] at d2;exact d1.trans d2.symm
    exact ⟨fun h=>hd12 (hch r1 r2 h1B h2B h),fun h=>hd13 (hch r1 r3 h1B h3B h),fun h=>hd23 (hch r2 r3 h2B h3B h)⟩
   have hst:=z46
    (fun s hs=>⟨subset_union_left,subset_union_right,(hfb s hs).2.2⟩) hfa (Finset.Subset.refl _) hfc
   rcases card_eq_one.mp (hkp r1 h1B).2.2.2 with ⟨z1,hz1⟩;rcases card_eq_one.mp (hkp r2 h2B).2.2.2 with ⟨z2,hz2⟩;rcases card_eq_one.mp (hkp r3 h3B).2.2.2 with ⟨z3,hz3⟩
   have hmc:z1≠ z2:=fun h=>hst.1 _ (by simp) _ (by simp) hfd (hz1.trans (h ▸ hz2.symm))
   have hmd:z1≠ z3:=fun h=>hst.1 _ (by simp) _ (by simp) hfe (hz1.trans (h ▸ hz3.symm))
   have hme:z2≠ z3:=fun h=>hst.1 _ (by simp) _ (by simp) hff (hz2.trans (h ▸ hz3.symm))
   have hp1:r1.1\C={z2,z3}:=(eq_of_subset_of_card_le
    (fun z hz=>by simp at hz;rcases hz with rfl | rfl;exact hst.2.1 _ (by simp) _ (by simp) hfd (hz2 ▸ by simp);exact hst.2.1 _ (by simp) _ (by simp) hfe (hz3 ▸ by simp))
    (by rw[(hkp r1 h1B).2.2.1,Finset.card_pair hme])).symm
   have hp2:r2.1\C={z1,z3}:=(eq_of_subset_of_card_le
    (fun z hz=>by simp at hz;rcases hz with rfl | rfl;exact hst.2.1 _ (by simp) _ (by simp) hfd.symm (hz1 ▸ by simp);exact hst.2.1 _ (by simp) _ (by simp) hff (hz3 ▸ by simp))
    (by rw[(hkp r2 h2B).2.2.1,Finset.card_pair hmd])).symm
   have hp3:r3.1\C={z1,z2}:=(eq_of_subset_of_card_le
    (fun z hz=>by simp at hz;rcases hz with rfl | rfl;exact hst.2.1 _ (by simp) _ (by simp) hfe.symm (hz1 ▸ by simp);exact hst.2.1 _ (by simp) _ (by simp) hff.symm (hz2 ▸ by simp))
    (by rw[(hkp r3 h3B).2.2.1,Finset.card_pair hmc])).symm
   have hmi:∀ x0:ZMod N,#(mkA y x0)=0:=fun x0=>by
    rw[card_eq_zero,eq_empty_iff_forall_notMem];intro rA hrA;have hf:=mem_filter.mp hrA;have hf3:=mem_filter.mp hf.1;have hAF:=(mem_sdiff.mp hf3.1).1
    have hml:∀ (rb:SRow (ZMod N)) (zb:ZMod N),rb∈mkB E_t→ rb.2\C={zb}→ zb∈rA.1\C:=by
     intro rb zb hrb hzb
     have hcg:rA≠ rb:=fun h=>by subst h;have:=(hkp rA hrb).2.1;rw[hf.2.2,card_singleton] at this;omega
     rcases (hcross rA hAF rb (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hrb).1).1).1 hcg).1 with ⟨z,hz⟩;have ⟨za,zb' ⟩:=mem_inter.mp hz
     have hmm:z∉C:=fun hzC=>by
      have e:z=y:=mem_singleton.mp (hf.2.1 ▸ mem_inter.mpr ⟨za,hzC⟩)
      have hmn:y∈rb.1∩C:=by rw[(hkp rb hrb).1];exact Finset.mem_singleton_self y
      exact disjoint_left.mp (hsub rb (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hrb).1).1).1).2.2
       (e ▸ (mem_inter.mp hmn).1) zb'
     have hzeq:z=zb:=mem_singleton.mp (hzb ▸ mem_sdiff.mpr ⟨zb',hmm⟩);exact hzeq ▸ mem_sdiff.mpr ⟨za,hmm⟩
    have hc3:3≤#(rA.1\C):=by
     have hmp:({z1,z2,z3}:Finset (ZMod N))⊆rA.1\C:=fun z hz=>by
      simp only[mem_insert,mem_singleton] at hz;rcases hz with h | h | h
      · rw[h];exact hml r1 z1 h1B hz1
      · rw[h];exact hml r2 z2 h2B hz2
      · rw[h];exact hml r3 z3 h3B hz3
     have:=card_le_card hmp
     rwa [card_insert_of_notMem (by simp[hmc,hmd]),Finset.card_pair hme] at this
    have hc1:=Finset.card_sdiff_add_card_inter rA.1 C;rw[hf.2.1,card_singleton,hf3.2] at hc1;omega
   have hmq:∀ S:Finset (ZMod N),S⊆({x1,x2,y'}:Finset (ZMod N))→#S=2→
    ∃ r∈mkB E_t,r.2∩C=S:=fun S hSs hSc=>by
    let P3:Finset (Finset (ZMod N)):={r1.2∩C,r2.2∩C,r3.2∩C}
    have hmr:#P3=3:=by
     rw[card_insert_of_notMem (by simp[hmb.1,hmb.2.1]),Finset.card_pair hmb.2.2]
    have hms:P3⊆({x1,x2,y'}:Finset (ZMod N)).powersetCard 2:=fun U hU=>by
     refine mem_powersetCard.mpr ⟨?_,?_⟩
     · have hr:∃ r∈mkB E_t,r.2∩C=U:=by simp[P3] at hU;rcases hU with rfl | rfl | rfl;exact ⟨r1,h1B,rfl⟩;exact ⟨r2,h2B,rfl⟩;exact ⟨r3,h3B,rfl⟩
       rcases hr with ⟨r,hr,rfl⟩;intro z hz;have ⟨hz2,hzC⟩:=mem_inter.mp hz;have hny:z≠ y:=fun h=>disjoint_left.mp (hsub r (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hr).1).1).1).2.2
        (mem_inter.mp ((hkp r hr).1 ▸ Finset.mem_singleton_self y)).1 (h ▸ hz2)
       rw[hC_perm] at hzC;simp only[mem_insert,mem_singleton] at hzC ⊢;rcases hzC with rfl | rfl | rfl | rfl
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact absurd rfl hny
       · exact Or.inr (Or.inr rfl)
     · simp[P3] at hU;rcases hU with rfl | rfl | rfl
       · exact (hkp r1 h1B).2.1
       · exact (hkp r2 h2B).2.1
       · exact (hkp r3 h3B).2.1
    have hmv:#(({x1,x2,y'}:Finset (ZMod N)).powersetCard 2)=3:=by
     have hmw:x1≠ y':=fun h=>by
      have hle3:#C≤3:=by
       rw[hC_perm,h,show ({y',x2,y,y'}:Finset (ZMod N))={x2,y,y'} by ext z;simp only[mem_insert,mem_singleton];exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp,by rintro (rfl | rfl | rfl) <;> simp⟩]
       exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
      omega
     have hmy:x2≠ y':=fun h=>by
      have hle3:#C≤3:=by
       rw[hC_perm,h,show ({x1,y',y,y'}:Finset (ZMod N))={x1,y,y'} by ext z;simp only[mem_insert,mem_singleton];exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp,by rintro (rfl | rfl | rfl) <;> simp⟩]
       exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
      omega
     rw[card_powersetCard,card_insert_of_notMem (by simp[hhb,hmw]),Finset.card_pair hmy];norm_num [Nat.choose]
    have hmz:=eq_of_subset_of_card_le hms (by rw[hmr,hmv])
    have hnb:S∈P3:=hmz.symm ▸ mem_powersetCard.mpr ⟨hSs,hSc⟩;simp[P3] at hnb;rcases hnb with h | h | h
    · exact ⟨r1,h1B,h.symm⟩
    · exact ⟨r2,h2B,h.symm⟩
    · exact ⟨r3,h3B,h.symm⟩
   have hnc:∀ (p q r:ZMod N),#({p,q,r}:Finset (ZMod N))≤3:=fun p q r=>
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
   have hnd:x1≠ y:=fun h=>by
    have:#C≤3:=by rw[hC_perm,h,show ({y,x2,y,y'}:Finset (ZMod N))={x2,y,y'} by ext z;simp only[mem_insert,mem_singleton];exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp,by rintro (rfl | rfl | rfl) <;> simp⟩];exact hnc _ _ _
    omega
   have hnf:x2≠ y:=fun h=>by
    have:#C≤3:=by rw[hC_perm,h,show ({x1,y,y,y'}:Finset (ZMod N))={x1,y,y'} by ext z;simp only[mem_insert,mem_singleton];exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp,by rintro (rfl | rfl | rfl) <;> simp⟩];exact hnc _ _ _
    omega
   have hmw:x1≠ y':=fun h=>by
    have:#C≤3:=by rw[hC_perm,h,show ({y',x2,y,y'}:Finset (ZMod N))={x2,y,y'} by ext z;simp only[mem_insert,mem_singleton];exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp,by rintro (rfl | rfl | rfl) <;> simp⟩];exact hnc _ _ _
    omega
   have hmy:x2≠ y':=fun h=>by
    have:#C≤3:=by rw[hC_perm,h,show ({x1,y',y,y'}:Finset (ZMod N))={x1,y,y'} by ext z;simp only[mem_insert,mem_singleton];exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp,by rintro (rfl | rfl | rfl) <;> simp⟩];exact hnc _ _ _
    omega
   have hng:∀ (Tk:Finset (ZMod N)) (xk xoth:ZMod N),Tk∈V→ Tk={xk,y}→
    xk∈({x1,x2}:Finset (ZMod N))→ xoth∈({x1,x2}:Finset (ZMod N))→ xk≠ xoth→
    #(mkC Tk)=0∧1≤#(mkB Tk)∧w Tk+(#(mkB Tk):ℚ) / 2≤1 / 2:=by
    intro Tk xk xoth hTkV hTk_eq hxk hxoth hne_x
    have hnh:xk≠ y:=by simp only[mem_insert,mem_singleton] at hxk;exact hxk.elim (· ▸ hnd) (· ▸ hnf)
    have hni:xoth≠ y:=by simp only[mem_insert,mem_singleton] at hxoth;exact hxoth.elim (· ▸ hnd) (· ▸ hnf)
    have hnj:xk≠ y':=by simp only[mem_insert,mem_singleton] at hxk;exact hxk.elim (· ▸ hmw) (· ▸ hmy)
    have hnk:xoth≠ y':=by simp only[mem_insert,mem_singleton] at hxoth;exact hxoth.elim (· ▸ hmw) (· ▸ hmy)
    have hnl:#Tk=2:=by rw[hTk_eq,Finset.card_pair hnh]
    have hC0:#(mkC Tk)=0:=by
     rw[card_eq_zero,eq_empty_iff_forall_notMem];intro rC hrC;have hnn:=(mem_filter.mp hrC).1;have hno:=(mem_sdiff.mp (mem_filter.mp hnn).1).1;have hhf:=(mem_filter.mp hrC).2;have hhc1:=Finset.card_sdiff_add_card_inter rC.1 C;have hhc2:=Finset.card_sdiff_add_card_inter rC.2 C;have heqC:=(hav rC (mem_filter.mp hnn).1).1
     have hnp:rC.1∩C=Tk:=eq_of_subset_of_card_le (mem_filter.mp hnn).2.1 (by omega)
     rcases card_eq_one.mp (show #(rC.2\C)=1 by omega) with ⟨q,hq⟩
     have hnq:∀ (rb:SRow (ZMod N)),rb∈mkB E_t→ q∈rb.1\C:=fun rb hrb=>by
      have hrbc:=(mem_filter.mp hrb).1;have hrbF:=(mem_sdiff.mp (mem_filter.mp hrbc).1).1
      have hcg:rb≠ rC:=fun h=>by
       subst h;have h1':=(hkp rb hrb).1;rw[hnp,hTk_eq] at h1'
       have hnx:xk∈({y}:Finset (ZMod N)):=by rw[← h1'];exact Finset.mem_insert_self xk _
       exact hnh (mem_singleton.mp hnx)
      rcases (hcross rb hrbF rC hno hcg).1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz
      have hnz:z∉C:=fun hzC=>by
       have e1:z=y:=mem_singleton.mp ((hkp rb hrb).1 ▸ mem_inter.mpr ⟨z1,hzC⟩)
       have hoa:y∈rC.1∩C:=by rw[hnp,hTk_eq];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
       exact disjoint_left.mp (hsub rC hno).2.2 (mem_inter.mp hoa).1 (e1 ▸ z2)
      exact mem_singleton.mp (hq ▸ mem_sdiff.mpr ⟨z2,hnz⟩) ▸ mem_sdiff.mpr ⟨z1,hnz⟩
     have hq1:=hnq r1 h1B;have hq2:=hnq r2 h2B;have hq3:=hnq r3 h3B;rw[hp1] at hq1;rw[hp2] at hq2;rw[hp3] at hq3;simp only[mem_insert,mem_singleton] at hq1 hq2 hq3;rcases hq1 with h1 | h1
     · rcases hq2 with h2 | h2
       · exact hmc (h2.symm.trans h1)
       · exact hme (h1.symm.trans h2)
     · rcases hq3 with h3 | h3
       · exact hmd (h3.symm.trans h1)
       · exact hme (h3.symm.trans h1)
    have hoc:({xoth,y'}:Finset (ZMod N))⊆{x1,x2,y'}:=fun z hz=>by
     simp only[mem_insert,mem_singleton] at hz hxoth ⊢;rcases hz with rfl | rfl
     · exact hxoth.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inl h))
     · exact Or.inr (Or.inr rfl)
    rcases hmq {xoth,y'} hoc (Finset.card_pair hnk) with ⟨rB,hrBB,hrB_pat⟩
    have hod:rB∈mkB Tk:=by
     have hf:=mem_filter.mp hrBB;have hc:=mem_filter.mp hf.1
     have hdj:Disjoint rB.2 Tk:=disjoint_right.mpr fun z hzT hz2=>by
      have hzC:z∈C:=mem_powerset.mp (mem_filter.mp hTkV).1 hzT;have hzm:=hrB_pat ▸ mem_inter.mpr ⟨hz2,hzC⟩;rw[hTk_eq] at hzT;simp only[mem_insert,mem_singleton] at hzT hzm;rcases hzT with h | h <;> rcases hzm with h' | h'
      · exact hne_x (h.symm.trans h')
      · exact hnj (h.symm.trans h')
      · exact hni (h'.symm.trans h)
      · exact hyy' (h.symm.trans h')
     exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc.1,by rw[(hkp rB hrBB).1,hTk_eq,singleton_subset_iff];simp,hdj⟩,hf.2⟩
    have hB1:1≤#(mkB Tk):=card_pos.mpr ⟨rB,hod⟩;have hvb:=hen Tk hTkV hnl;have hb:=hvb.2.2.1 hC0 hB1
    have hog:w Tk+(#(mkB Tk):ℚ) / 2≤1 / 2:=by
     by_cases ht1:#(mkB Tk)=1
     · rw[ht1] at hb ⊢;push_cast at hb ⊢;linarith
     · have ht2:#(mkB Tk)=2:=by omega
       have hoi:∃ r2∈mkB Tk,r2≠ rB:=by
        rcases exists_mem_ne (by omega:1<#(mkB Tk)) rB with ⟨r2,hr2,haw⟩;exact ⟨r2,hr2,haw⟩
       rcases hoi with ⟨r2,hr2,haw⟩
       have hoj:(#(r2.1\C)=2∧#(r2.2\C)=1)∨(#(r2.1\C)=1∧#(r2.2\C)=2):=by
        have h3:=(hdp Tk hTkV r2 (mem_filter.mp hr2).1).mpr hr2;have hgf:=hea Tk hTkV hnl _ (Finset.mem_image_of_mem _ (mem_filter.mp hr2).1);dsimp only at hgf;have:=card_pos.mpr hgf.1;have:=card_pos.mpr hgf.2.1;omega
       rcases hoj with h21' | h12'
       ·
        exfalso;have h2f:=mem_filter.mp hr2;have h2c:=mem_filter.mp h2f.1
        have hsz:=haz Tk hTkV r2 h2f.1;have heq:=(hav r2 (mem_filter.mp h2f.1).1).1;have hcr2:=hax r2 (mem_filter.mp h2f.1).1
        have hom:r2.1∩C={y}:=by
         rcases hcr2.1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz
         have hzC:z∈C:=by simp only[mem_insert,mem_singleton] at z2;rcases z2 with rfl | rfl <;> simp[C]
         have hzT:=h2c.2.1 (mem_inter.mpr ⟨z1,hzC⟩);rw[hTk_eq] at hzT
         have hzy:z=y:=by
          simp only[mem_insert,mem_singleton] at hzT z2;refine hzT.resolve_left fun h=>?_
          have hoo:xk=a∨xk=b:=by
           simp only[mem_insert,mem_singleton] at hxk hx1 hx2;rcases hxk with rfl | rfl <;> assumption
          rw[h] at z2;rcases hoo with rfl | rfl <;> rcases z2 with h' | h'
          · exact hk.1 h'
          · exact hk.2.1 h'
          · exact hk.2.2.1 h'
          · exact hk.2.2.2 h'
         exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (hzy ▸ mem_inter.mpr ⟨z1,hzC⟩)) (by have:=Finset.card_sdiff_add_card_inter r2.1 C;rw[card_singleton];omega)).symm
        have h2E:r2∈mkB E_t:=mem_filter.mpr
         ⟨mem_filter.mpr ⟨h2c.1,by rw[hom,hEe],disjoint_right.mpr fun z hzE hz2=>by rw[hEe,mem_singleton] at hzE;exact disjoint_left.mp (hsub r2 (mem_sdiff.mp h2c.1).1).2.2 (mem_inter.mp (hom ▸ Finset.mem_singleton_self y)).1 (hzE ▸ hz2)⟩,h2f.2⟩
        have hoq:r2.2∩C={xoth,y'}:=by
         have hbe:r2.2∩C⊆C\Tk:=fun z hz=>mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun h=>disjoint_left.mp h2c.2.2 (mem_inter.mp hz).1 h⟩
         have hos:C\Tk={xoth,y'}:=by
          ext z;simp only[mem_sdiff,hC_perm,hTk_eq]
          have hC':({x1,x2,y,y'}:Finset (ZMod N))={xk,xoth,y,y'}:=by
           change insert x1 (insert x2 _)=insert xk (insert xoth _);simp only[mem_insert,mem_singleton] at hxk hxoth;rcases hxk with rfl | rfl <;> rcases hxoth with rfl | rfl
           · exact absurd rfl hne_x
           · rfl
           · exact Finset.insert_comm _ _ _
           · exact absurd rfl hne_x
          rw[hC'];simp only[mem_insert,mem_singleton];constructor
          · rintro ⟨h1 | h1 | h1 | h1,hnt⟩
            · exact absurd (Or.inl h1) hnt
            · exact Or.inl h1
            · exact absurd (Or.inr h1) hnt
            · exact Or.inr h1
          · rintro (rfl | rfl)
            · refine ⟨Or.inr (Or.inl rfl),by rintro (h | h);exact hne_x h.symm;exact hni h⟩
            · refine ⟨Or.inr (Or.inr (Or.inr rfl)),by rintro (h | h);exact hnj h.symm;exact hyy' h.symm⟩
         rw[hos] at hbe
         exact eq_of_subset_of_card_le hbe (by rw[Finset.card_pair hnk];exact (hkp r2 h2E).2.1.ge)
        rw[hBeq] at h2E hrBB;simp only[mem_insert,mem_singleton] at h2E hrBB;rcases h2E with rfl | rfl | rfl <;> rcases hrBB with rfl | rfl | rfl
        · exact haw rfl
        · exact hmb.1 (hoq.trans hrB_pat.symm)
        · exact hmb.2.1 (hoq.trans hrB_pat.symm)
        · exact hmb.1 (hrB_pat.trans hoq.symm)
        · exact haw rfl
        · exact hmb.2.2 (hoq.trans hrB_pat.symm)
        · exact hmb.2.1 (hrB_pat.trans hoq.symm)
        · exact hmb.2.2 (hrB_pat.trans hoq.symm)
        · exact haw rfl
       · have hou:=hb.2.2.2 ⟨rB,hod,(hkp rB hrBB).2.2.1,(hkp rB hrBB).2.2.2⟩ ⟨r2,hr2,h12'.1,h12'.2⟩;rw[hou,ht2];norm_num
    exact ⟨hC0,hB1,hog⟩
   have hi:=hng Ti x1 x2 hTiV hTi_eq (by simp) (by simp) hhb
   have hj:=hng Tj x2 x1 hTjV hTj_eq (by simp) (by simp) hhb.symm
   exact ⟨hmi x2,hmi x1,hi.1,hj.1,hi.2.1,hj.2.1,hi.2.2,hj.2.2⟩
 have hov:=hkl E12 T1 T2 c d a b rfl (by rw[show C={a,b,c,d} from rfl]) hkf hkb hkc (by simp) (by simp) (by simp) hab hcd
  (by simp[T1]) (by simp[T1,hab.symm,hk.2.2.1]) (by simp[T2]) (by simp[T2,hab,hk.1]) rfl rfl
 have how:=hkl E34 T3 T4 d c b a rfl (by ext z;simp only[C,mem_insert,mem_singleton];constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)) hkg hkd hke (by simp) (by simp) (by simp) hab.symm hcd.symm
  (by simp[T3]) (by simp[T3,hab,hk.2.1]) (by simp[T4]) (by simp[T4,hab.symm,hk.2.2.2]) rfl rfl
 have hox: ∑ r∈F,z5 r=1 / 16+(1 / 16:ℚ)* ∑ T∈V,μ T:=by
  have hoy: ∑ r∈R2,z5 r=1 / 16:=by
   change ∑ r∈F.filter fun r=>#r.1=2,z5 r=1 / 16;rw[hR2_eq,sum_singleton,z39 l n]
  have hoz:=hn.2;rw[hoy] at hoz;change ∑ r∈F,z5 r=1 / 16+(2:ℚ)^(-(#C:ℤ))* ∑ T∈V,μ T at hoz;rw[hh] at hoz;norm_num at hoz;exact hoz
 have hsum_μ: ∑ T∈V,w T=32* ∑ T∈V,μ T - 90:=by
  rw[show ∑ T∈V,w T= ∑ T∈V,(32*μ T - 10) from rfl,sum_sub_distrib,← mul_sum];simp[har];norm_num
 have hpc:t1≤2:=by
  by_cases hC0:#(mkC T1)=0
  · by_cases hB0:t1=0
    · omega
    · exact ((hen T1 hkb (Finset.card_pair hk.1)).2.2.1 hC0 (by omega)).1
  · exact ((hen T1 hkb (Finset.card_pair hk.1)).2.2.2 (by omega)).1.trans (by omega)
 have hpd:t2≤2:=by
  by_cases hC0:#(mkC T2)=0
  · by_cases hB0:t2=0
    · omega
    · exact ((hen T2 hkc (Finset.card_pair hk.2.2.1)).2.2.1 hC0 (by omega)).1
  · exact ((hen T2 hkc (Finset.card_pair hk.2.2.1)).2.2.2 (by omega)).1.trans (by omega)
 have hpe:t3≤2:=by
  by_cases hC0:#(mkC T3)=0
  · by_cases hB0:t3=0
    · omega
    · exact ((hen T3 hkd (Finset.card_pair hk.2.2.2)).2.2.1 hC0 (by omega)).1
  · exact ((hen T3 hkd (Finset.card_pair hk.2.2.2)).2.2.2 (by omega)).1.trans (by omega)
 have hpf:t4≤2:=by
  by_cases hC0:#(mkC T4)=0
  · by_cases hB0:t4=0
    · omega
    · exact ((hen T4 hke (Finset.card_pair hk.2.1)).2.2.1 hC0 (by omega)).1
  · exact ((hen T4 hke (Finset.card_pair hk.2.1)).2.2.2 (by omega)).1.trans (by omega)
 have hpg:t1=0→ a1=0→ w T1≤1:=fun ht ha=>by
  by_cases hC0:#(mkC T1)=0
  · exact (hc1.2.2.1 hC0 ht ha).trans (by norm_num)
  · exact hc1.2.1 (by omega) ht ha
 have hph:t2=0→ a2=0→ w T2≤1:=fun ht ha=>by
  by_cases hC0:#(mkC T2)=0
  · exact (hc2.2.2.1 hC0 ht ha).trans (by norm_num)
  · exact hc2.2.1 (by omega) ht ha
 have hpi:t3=0→ a3=0→ w T3≤1:=fun ht ha=>by
  by_cases hC0:#(mkC T3)=0
  · exact (hc3.2.2.1 hC0 ht ha).trans (by norm_num)
  · exact hc3.2.1 (by omega) ht ha
 have hpj:t4=0→ a4=0→ w T4≤1:=fun ht ha=>by
  by_cases hC0:#(mkC T4)=0
  · exact (hc4.2.2.1 hC0 ht ha).trans (by norm_num)
  · exact hc4.2.1 (by omega) ht ha
 have hpk:t1=2→ a1=0→ w T1+(t1:ℚ) / 2≤2:=fun ht ha=>by
  by_cases hC0:#(mkC T1)=0
  · exact hc1.2.2.2.2 hC0 ht ha
  · have:=((hen T1 hkb (Finset.card_pair hk.1)).2.2.2 (by omega)).1;omega
 have hpl:t2=2→ a2=0→ w T2+(t2:ℚ) / 2≤2:=fun ht ha=>by
  by_cases hC0:#(mkC T2)=0
  · exact hc2.2.2.2.2 hC0 ht ha
  · have:=((hen T2 hkc (Finset.card_pair hk.2.2.1)).2.2.2 (by omega)).1;omega
 have hpm:t3=2→ a3=0→ w T3+(t3:ℚ) / 2≤2:=fun ht ha=>by
  by_cases hC0:#(mkC T3)=0
  · exact hc3.2.2.2.2 hC0 ht ha
  · have:=((hen T3 hkd (Finset.card_pair hk.2.2.2)).2.2.2 (by omega)).1;omega
 have hpn:t4=2→ a4=0→ w T4+(t4:ℚ) / 2≤2:=fun ht ha=>by
  by_cases hC0:#(mkC T4)=0
  · exact hc4.2.2.2.2 hC0 ht ha
  · have:=((hen T4 hke (Finset.card_pair hk.2.1)).2.2.2 (by omega)).1;omega
 exact ⟨hox,hag,hsum_μ,⟨hci,hcj,hck,hcl⟩,hcp,hcy,
  ⟨hpc,hpd,hpe,hpf⟩,
  hc1.1,hc2.1,hc3.1,hc4.1,hki.1,
  fun h=>⟨h.2,hki.2 h⟩,
  ⟨hpg,hph,hpi,hpj⟩,
  ⟨hpk,hpl,hpm,hpn⟩,
  ⟨hov.1,hov.2.1,hov.2.2.1,fun h=>by have:=hov.2.2.2 h;exact ⟨this.1,this.2.1,this.2.2.2.2.2.2.1,this.2.2.2.2.2.2.2⟩⟩,
  ⟨how.1,how.2.1,how.2.2.1,fun h=>by have:=how.2.2.2 h;exact ⟨this.1,this.2.1,this.2.2.2.2.2.2.1,this.2.2.2.2.2.2.2⟩⟩⟩
set_option maxHeartbeats 4000000 in
theorem m2_eq_one_le {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hbal:∀ r∈F,#r.1=#r.2∧2≤#r.1)
 (hm2:#(F.filter fun r=>#r.1=2)=1) :
 ∑ r∈F,z5 r≤67 / 256:=by
 rcases card_eq_one.mp hm2 with ⟨r0,hR2_eq⟩
 have e:r0∈F.filter fun r=>#r.1=2:=by rw[hR2_eq];simp
 have f:=(mem_filter.mp e).1;have g:#r0.1=2:=(mem_filter.mp e).2;have j:#r0.2=2:=(hbal r0 f).1.symm.trans g;rcases card_eq_two.mp g with ⟨a,b,hab,h1_eq⟩;rcases card_eq_two.mp j with ⟨c,d,hcd,h2_eq⟩
 have k:a≠ c∧a≠ d∧b≠ c∧b≠ d:=by
  have hd:=disjoint_left.mp (hsub r0 f).2.2;rw[h1_eq,h2_eq] at hd
  exact ⟨fun h=>hd (Finset.mem_insert_self a _) (by rw[h];exact Finset.mem_insert_self c _),
   fun h=>hd (Finset.mem_insert_self a _) (by rw[h];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d)),
   fun h=>hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) (by rw[h];exact Finset.mem_insert_self c _),
   fun h=>hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) (by rw[h];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d))⟩
 have l:=z56 hN hEA hA hinj hsub hcross hdisp hbal hR2_eq hab hcd h1_eq h2_eq;have m:=z40 hsub hcross hdisp hbal
 have n:(F.image Prod.swap).filter (fun r=>#r.1=2)={r0.swap}:=by
  ext s;simp only[mem_filter,mem_image,mem_singleton];constructor
  · rintro ⟨⟨r,hr,rfl⟩,h2⟩
    have:r∈F.filter fun r=>#r.1=2:=mem_filter.mpr ⟨hr,(hbal r hr).1.trans h2⟩
    rw[hR2_eq,mem_singleton] at this;rw[this]
  · rintro rfl;exact ⟨⟨r0,f,rfl⟩,j⟩
 have o:=z56 hN hEA hA hinj m.1 m.2.1 m.2.2.1 m.2.2.2.1 n hcd hab h2_eq h1_eq
 let C:Finset (ZMod N):={a,b,c,d}
 let C':Finset (ZMod N):={c,d,a,b}
 have p:C' =C:=by
  ext z;simp only[C,C',mem_insert,mem_singleton]
  constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
 have q:∀ (r:SRow (ZMod N)) (T:Finset (ZMod N)),T⊆C→
  (r.1∩C⊆T∧Disjoint r.2 T↔r.2∩C⊆C\T∧Disjoint r.1 (C\T)):=fun r T hTC=>by
  constructor
  · rintro ⟨h1,h2⟩;refine ⟨fun z hz=>mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun hT=>disjoint_left.mp h2 (mem_inter.mp hz).1 hT⟩,
     disjoint_right.mpr fun z hz h1z=>(mem_sdiff.mp hz).2 (h1 (mem_inter.mpr ⟨h1z,(mem_sdiff.mp hz).1⟩))⟩
  · rintro ⟨h1,h2⟩;refine ⟨fun z hz=>by by_contra hn;exact disjoint_left.mp h2 (mem_inter.mp hz).1 (mem_sdiff.mpr ⟨(mem_inter.mp hz).2,hn⟩),
     disjoint_left.mpr fun z h2z hT=>(mem_sdiff.mp (h1 (mem_inter.mpr ⟨h2z,hTC hT⟩))).2 hT⟩
 have t:∀ T:Finset (ZMod N),T⊆C→
  ((F.image Prod.swap\(F.image Prod.swap).filter (fun r=>#r.1=2)).filter fun r=>r.1∩C' ⊆C\T∧Disjoint r.2 (C\T))=
  (((F\F.filter (fun r=>#r.1=2)).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T)).image Prod.swap:=by
  intro T hTC;ext s;simp only[mem_filter,mem_sdiff,mem_image,p,n,mem_singleton,hR2_eq];constructor
  · rintro ⟨⟨⟨r,hr,rfl⟩,hnr⟩,h1,h2⟩
    exact ⟨r,⟨⟨hr,fun h=>hnr (by rw[h])⟩,(q r T hTC).mpr ⟨h1,h2⟩⟩,rfl⟩
  · rintro ⟨r,⟨⟨hr,hnr⟩,h1,h2⟩,rfl⟩;exact ⟨⟨⟨r,hr,rfl⟩,fun h=>hnr (Prod.swap_injective h)⟩,(q r T hTC).mp ⟨h1,h2⟩⟩
 have u:∀ T:Finset (ZMod N),T⊆C→
  #(z54 (F.image Prod.swap) c d a b (C\T))=#(z54 F a b c d T):=by
  intro T hTC;unfold z54 z51 s6R2 s6C;have v:=t T hTC;dsimp only[C'] at v;rw[v];refine Finset.card_bij (fun s _ => s.swap)
   (fun s hs=>by
    rcases mem_filter.mp hs with ⟨hm,h3,h3c⟩;rcases mem_image.mp hm with ⟨r,hr,rfl⟩;have w:=(mem_sdiff.mp (mem_filter.mp hr).1).1;rw[show ({c,d,a,b}:Finset (ZMod N))=C from p] at h3c
    exact mem_filter.mpr ⟨hr,(hbal r w).1.trans h3,by rw[add_comm];exact h3c⟩)
   (fun _ _ _ _ h=>Prod.swap_injective h)
   (fun r hr=>by
    rcases mem_filter.mp hr with ⟨hrc,h3,h3c⟩;have w:=(mem_sdiff.mp (mem_filter.mp hrc).1).1
    exact ⟨r.swap,mem_filter.mpr ⟨Finset.mem_image_of_mem _ hrc,(hbal r w).1.symm.trans h3,by
     rw[show ({c,d,a,b}:Finset (ZMod N))=C from p];dsimp[Prod.swap];rw[add_comm];exact h3c⟩,Prod.swap_swap r⟩)
 have ha:∀ (x y:ZMod N),
  #(z53 (F.image Prod.swap) c d a b x y)=#(z53 F a b c d y x):=by
  intro x y;unfold z53 s6R3 s6R2 s6C;rw[show ({c,d,a,b}:Finset (ZMod N))=C from p];refine Finset.card_bij (fun s _ => s.swap)
   (fun s hs=>by
    rcases mem_filter.mp hs with ⟨hm,h1,h2⟩;rcases mem_filter.mp hm with ⟨hd,h3⟩;rcases mem_sdiff.mp hd with ⟨him,hnr⟩;rcases mem_image.mp him with ⟨r,hr,rfl⟩;rw[n,mem_singleton] at hnr
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hr,by rw[hR2_eq,mem_singleton];exact fun h=>hnr (congrArg Prod.swap h)⟩,(hbal r hr).1.trans h3⟩,h2,h1⟩)
   (fun _ _ _ _ h=>Prod.swap_injective h)
   (fun r hr=>by
    rcases mem_filter.mp hr with ⟨hm,h1,h2⟩;rcases mem_filter.mp hm with ⟨hd,h3⟩;rcases mem_sdiff.mp hd with ⟨w,hnr⟩;rw[hR2_eq,mem_singleton] at hnr
    exact ⟨r.swap,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ w,by rw[n,mem_singleton];exact fun h=>hnr (Prod.swap_injective h)⟩,(hbal r w).1.symm.trans h3⟩,h2,h1⟩,Prod.swap_swap r⟩)
 have hμ_eq:∀ T:Finset (ZMod N),T⊆C→
  s6W (F.image Prod.swap) c d a b (C\T)=s6W F a b c d T:=by
  intro T hTC;unfold s6W s6Mu z52 z51 s6R2 s6C;have v:=t T hTC;dsimp only[C'] at v;congr 2;rw[v]
  let src:=(((F\F.filter (fun r=>#r.1=2)).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T)).image (fun r=>(r.1\C,r.2\C))
  have heq:(((F\F.filter (fun r=>#r.1=2)).filter fun r=>r.1∩C⊆T∧Disjoint r.2 T).image Prod.swap).image (fun r=>(r.1\{c,d,a,b},r.2\{c,d,a,b}))=src.image Prod.swap:=by
   ext s;simp only[src,mem_image,show ({c,d,a,b}:Finset (ZMod N))=C from p];constructor
   · rintro ⟨_,⟨r,hr,rfl⟩,rfl⟩;exact ⟨(r.1\C,r.2\C),⟨r,hr,rfl⟩,rfl⟩
   · rintro ⟨_,⟨r,hr,rfl⟩,rfl⟩;exact ⟨r.swap,⟨r,hr,rfl⟩,rfl⟩
  rw[heq,sum_image (fun _ _ _ _ h=>Prod.swap_injective h)]
  exact sum_congr rfl fun s _ => by unfold z5;dsimp[Prod.swap];rw[add_comm]
 have hc:C\({b,c,d}:Finset (ZMod N))={a}:=z4d hab k.1 k.2.1
 have he:C\({a,c,d}:Finset (ZMod N))={b}:=by
  rw[show C={b,a,c,d} by dsimp[C];exact Finset.insert_comm a b {c,d}];exact z4d hab.symm k.2.2.1 k.2.2.2
 have hf:C\({b,d}:Finset (ZMod N))={c,a}:=by
  rw[show C={c,a,b,d} by dsimp[C];rw[Finset.insert_comm b c {d},Finset.insert_comm a c {b,d}]];exact z4e k.2.2.1.symm hcd hab k.2.1
 have hg:C\({b,c}:Finset (ZMod N))={d,a}:=by
  rw[show C={d,a,b,c} by dsimp[C];rw[Finset.pair_comm c d,Finset.insert_comm b d {c},Finset.insert_comm a d {b,c}]];exact z4e k.2.2.2.symm hcd.symm hab k.1
 have hh:C\({a,c}:Finset (ZMod N))={d,b}:=by
  rw[show C={d,b,a,c} by dsimp[C];rw[Finset.insert_comm a b {c,d},Finset.pair_comm c d,Finset.insert_comm a d {c},Finset.insert_comm b d {a,c}]];exact z4e k.2.1.symm hcd.symm hab.symm k.2.2.1
 have hi:C\({a,d}:Finset (ZMod N))={c,b}:=by
  rw[show C={c,b,a,d} by dsimp[C];rw[Finset.insert_comm a b {c,d},Finset.insert_comm a c {d},Finset.insert_comm b c {a,d}]];exact z4e k.1.symm hcd hab.symm k.2.2.2
 have hj:({b,c,d}:Finset (ZMod N))⊆C:=fun z hz=>by simp only[C,mem_insert,mem_singleton] at hz ⊢;exact Or.inr hz
 have hk:({a,c,d}:Finset (ZMod N))⊆C:=fun z hz=>by simp only[C,mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl | rfl | rfl <;> simp
 have hl:({a,c}:Finset (ZMod N))⊆C:=fun z hz=>by simp only[C,mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl | rfl <;> simp
 have ho:({b,c}:Finset (ZMod N))⊆C:=fun z hz=>by simp only[C,mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl | rfl <;> simp
 have hp:({b,d}:Finset (ZMod N))⊆C:=fun z hz=>by simp only[C,mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl | rfl <;> simp
 have hq:({a,d}:Finset (ZMod N))⊆C:=fun z hz=>by simp only[C,mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl | rfl <;> simp
 have ht:=o.hE12;rw[show ({c,a}:Finset (ZMod N))=C\{b,d} from hf.symm,
  show ({d,a}:Finset (ZMod N))=C\{b,c} from hg.symm,
  show ({a}:Finset (ZMod N))=C\{b,c,d} from hc.symm,
  u _ hj,u _ hp,u _ ho,
  hμ_eq _ hj,hμ_eq _ hp,hμ_eq _ ho,
  ha a d,ha a c] at ht
 have hu:=o.hE34;rw[show ({d,b}:Finset (ZMod N))=C\{a,c} from hh.symm,
  show ({c,b}:Finset (ZMod N))=C\{a,d} from hi.symm,
  show ({b}:Finset (ZMod N))=C\{a,c,d} from he.symm,
  u _ hk,u _ hl,u _ hq,
  hμ_eq _ hk,hμ_eq _ hl,hμ_eq _ hq,
  ha b c,ha b d] at hu
 have hW:=z4b (w0:=s6W F a b c d {c,d})
  (eps:=1≤#(z55 F a b c d {c,d})∧#(z54 F a b c d {c,d})=1)
  l.ha_le l.ha_sum
  ⟨l.hE12.1,ht.1,l.hE34.1,hu.1⟩ l.hB_cnt
  l.hw1 l.hw2 l.hw3 l.hw4 (by convert l.hw0) l.heps_a
  l.ht0.1 l.ht0.2.1 l.ht0.2.2.1 l.ht0.2.2.2
  l.ht2.1 l.ht2.2.1 l.ht2.2.2.1 l.ht2.2.2.2
  l.hE12.2.1 (by rw[min_comm];exact ht.2.1) l.hE34.2.1 (by rw[min_comm];exact hu.2.1)
  l.hE12.2.2.1 (fun h ha2 ha3=>ht.2.2.1 h ha3 ha2) l.hE34.2.2.1 (fun h ha4 ha1=>hu.2.2.1 h ha1 ha4)
  (fun h=>by have:=l.hE12.2.2.2 h;exact ⟨this.1,this.2.1,this.2.2.1,this.2.2.2⟩)
  (fun h=>by have:=ht.2.2.2 h;exact ⟨this.2.1,this.1,this.2.2.2,this.2.2.1⟩)
  (fun h=>by have:=l.hE34.2.2.2 h;exact ⟨this.1,this.2.1,this.2.2.1,this.2.2.2⟩)
  (fun h=>by have:=hu.2.2.2 h;exact ⟨this.2.1,this.1,this.2.2.2,this.2.2.1⟩)
  l.ht_le
 linarith [l.htot,l.hVsum,l.hsumMu]
lemma z57 {q:ℕ} (hq:3≤ q):z8 (q+1) q≤35 / 128:=by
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
lemma z58 {q:ℕ} (hq:1≤ q):z8 (q+2) q≤1 / 4:=by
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
theorem z59 {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A)
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hbal:∀ r∈F,#r.1=#r.2∧2≤#r.1) :
 ∑ r∈F,z5 r≤67 / 256:=by
 let m2:=#(F.filter fun r=>#r.1=2)
 by_cases h0:m2=0
 · have a:∀ r∈F,#r.1=#r.2∧3≤#r.1:=fun r hr=>by
    have ⟨he,h2⟩:=hbal r hr;refine ⟨he,?_⟩
    by_contra hlt
    have:r∈F.filter fun r=>#r.1=2:=mem_filter.mpr ⟨hr,by omega⟩
    exact absurd (card_eq_zero.mp h0) (Finset.nonempty_iff_ne_empty.mp ⟨r,this⟩)
   exact (z42 hN hEA hA hinj hsub hcross hdisp a).trans (by norm_num)
 · by_cases h1:m2=1
   · exact m2_eq_one_le hN hEA hA hinj hsub hcross hdisp hbal h1
   · exact (z43 hN hEA hA hinj hsub hcross hdisp hbal (by omega)).trans (by norm_num)
theorem lemma41_balanced_lt_third {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A)
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hbal:∀ r∈F,#r.1=#r.2∧1≤#r.1) :
 ∑ r∈F,z5 r<1 / 3:=by
 suffices aux:∀ m:ℕ,∀ (E':Finset (ZMod N)),#E' ≤ m→ E' ⊆A→
  ∀ (F':Finset (SRow (ZMod N))) (δ':ZMod N),
  (∀ r∈F',r.1⊆E' ∧r.2⊆E' ∧Disjoint r.1 r.2)→
  z4 F' →
  (∀ r∈F',∑ x∈r.1,x - ∑ x∈r.2,x=δ')→
  (∀ r∈F',#r.1=#r.2∧1≤#r.1)→
  ∑ r∈F',z5 r<1 / 3 from aux #E E le_rfl hEA F δ hsub hcross hdisp hbal
 intro m;induction m with
 | zero=>
  intro E' hE0 _ F' _ hsub' _ _ hbal'
  have c:F' =∅:=Finset.eq_empty_of_forall_notMem fun r hr=>by
   have hc:=(card_le_card (hsub' r hr).1).trans hE0
   have:=(hbal' r hr).2;omega
  rw[c];norm_num
 | succ m ih=>
  intro E' hEm hE'A F' δ' hsub' hcr' hdisp' hbal';by_cases hl:∃ r0∈F',#r0.1=1
  · rcases hl with ⟨r0,hr0F,hp1⟩
    have d:#r0.2=1:=(hbal' r0 hr0F).1.symm.trans hp1;rcases card_eq_one.mp hp1 with ⟨x,hx⟩;rcases card_eq_one.mp d with ⟨y,hy⟩;have e:x∈E':=(hsub' r0 hr0F).1 (hx ▸ Finset.mem_singleton_self x);have f:y∈E':=(hsub' r0 hr0F).2.1 (hy ▸ Finset.mem_singleton_self y);have j:x≠ y:=fun h=>disjoint_left.mp (hsub' r0 hr0F).2.2
     (hx ▸ Finset.mem_singleton_self x) (h ▸ hy ▸ Finset.mem_singleton_self y)
    let F1:=F'.erase r0
    have k:∀ r∈F1,y∈r.1:=fun r hr=>by
     rcases (hcr' r (qme hr) r0 hr0F (mem_erase.mp hr).1).1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;rw[hy,mem_singleton] at z2;exact z2 ▸ z1
    have l:∀ r∈F1,x∈r.2:=fun r hr=>by
     rcases (hcr' r (qme hr) r0 hr0F (mem_erase.mp hr).1).2 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;rw[hx,mem_singleton] at z1;exact z1 ▸ z2
    let G:=F1.image fun r=>(r.1.erase y,r.2.erase x)
    let E2:=E' \{x,y}
    have n:Set.InjOn (fun r:SRow (ZMod N)=>(r.1.erase y,r.2.erase x)) (F1:Set (SRow (ZMod N))):=by
     intro a ha b hb he;have h1:a.1.erase y=b.1.erase y:=congrArg Prod.fst he;have h2:a.2.erase x=b.2.erase x:=congrArg Prod.snd he;exact Prod.ext
      (by rw[← insert_erase (k a ha),← insert_erase (k b hb),h1])
      (by rw[← insert_erase (l a ha),← insert_erase (l b hb),h2])
    have o:∀ g∈G,g.1⊆E2∧g.2⊆E2∧Disjoint g.1 g.2:=fun g hg=>by
     rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have p:=qme hr
     refine ⟨fun z hz=>mem_sdiff.mpr ⟨(hsub' r p).1 (qme hz),by
      simp only[mem_insert,mem_singleton,not_or];exact ⟨fun h=>disjoint_left.mp (hsub' r p).2.2 (qme hz) (h ▸ l r hr),(mem_erase.mp hz).1⟩⟩,
      fun z hz=>mem_sdiff.mpr ⟨(hsub' r p).2.1 (qme hz),by
       simp only[mem_insert,mem_singleton,not_or];exact ⟨(mem_erase.mp hz).1,fun h=>disjoint_right.mp (hsub' r p).2.2 (qme hz) (h ▸ k r hr)⟩⟩,
      Disjoint.mono (erase_subset _ _) (erase_subset _ _) (hsub' r p).2.2⟩
    have q:z4 G:=fun g1 hg1 g2 hg2 hneg=>by
     rcases mem_image.mp hg1 with ⟨a,ha,rfl⟩;rcases mem_image.mp hg2 with ⟨b,hb,rfl⟩
     have ⟨hc1,hc2⟩:=hcr' a (qme ha) b (qme hb) (fun h=>hneg (by subst h;rfl))
     constructor
     · rcases hc1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz
       exact ⟨z,mem_inter.mpr ⟨mem_erase.mpr ⟨fun h=>disjoint_right.mp (hsub' b (qme hb)).2.2 z2 (h ▸ k b hb),z1⟩,
        mem_erase.mpr ⟨fun h=>disjoint_left.mp (hsub' a (qme ha)).2.2 z1 (h ▸ l a ha),z2⟩⟩⟩
     · rcases hc2 with ⟨z,hz⟩;have ⟨z2,z1⟩:=mem_inter.mp hz
       exact ⟨z,mem_inter.mpr ⟨mem_erase.mpr ⟨fun h=>disjoint_right.mp (hsub' a (qme ha)).2.2 z1 (h ▸ k a ha),z2⟩,
        mem_erase.mpr ⟨fun h=>disjoint_left.mp (hsub' b (qme hb)).2.2 z2 (h ▸ l b hb),z1⟩⟩⟩
    have s:x - y=δ':=by
     have:=hdisp' r0 hr0F;rwa [hx,hy,sum_singleton,sum_singleton] at this
    have t:∀ g∈G,∑ z∈g.1,z - ∑ z∈g.2,z=2*δ':=fun g hg=>by
     rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have p:=qme hr;have u:=Finset.add_sum_erase r.1 id (k r hr);have v:=Finset.add_sum_erase r.2 id (l r hr);dsimp[id] at u v ⊢;linear_combination hdisp' r p+u - v+s
    have w:∀ g∈G,#g.1=#g.2∧1≤#g.1:=fun g hg=>by
     rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have p:=qme hr;have he:=(hbal' r p).1;have hp_c:=card_erase_of_mem (k r hr);have hq_c:=card_erase_of_mem (l r hr);have hge1:=card_pos.mpr ⟨y,k r hr⟩
     have hne1:#r.1≠1:=fun h1=>by
      have hr1:r.1={y}:=(eq_of_subset_of_card_le (singleton_subset_iff.mpr (k r hr)) (by simp[h1])).symm
      have hr2:r.2={x}:=(eq_of_subset_of_card_le (singleton_subset_iff.mpr (l r hr)) (by rw[card_singleton];have:=(hbal' r p).1;omega)).symm
      have hh:=hdisp' r p;rw[hr1,hr2,sum_singleton,sum_singleton] at hh
      exact j (hinj (hE'A e) (hE'A f) (by linear_combination s - hh))
     exact ⟨by dsimp only;omega,by dsimp only;omega⟩
    have hi:#E2≤ m:=by
     have hs:=card_sdiff_add_card_eq_card (show ({x,y}:Finset (ZMod N))⊆E' by intro z hz;simp at hz;exact hz.elim (· ▸ e) (· ▸ f))
     rw[Finset.card_pair j] at hs;dsimp[E2];omega
    have hG_lt:=ih E2 hi (sdiff_subset.trans hE'A) G (2*δ') o q t w
    have hj: ∑ r∈F1,z5 r=(1 / 4:ℚ)* ∑ g∈G,z5 g:=by
     rw[mul_sum,sum_image n];refine sum_congr rfl fun r hr=>?_;unfold z5;dsimp only;rw[card_erase_of_mem (k r hr),card_erase_of_mem (l r hr)];have hp_pos:=card_pos.mpr ⟨y,k r hr⟩;have hq_pos:=card_pos.mpr ⟨x,l r hr⟩
     rw[show #r.1+#r.2=(#r.1 - 1+(#r.2 - 1))+2 by omega,pow_add];norm_num
    rw[← Finset.add_sum_erase F' z5 hr0F,z3a hp1 d,show F'.erase r0=F1 from rfl,hj];linarith
  · push Not at hl
    have hk:∀ r∈F',#r.1=#r.2∧2≤#r.1:=fun r hr=>by
     have ⟨he,h1⟩:=hbal' r hr;have hne:=hl r hr;exact ⟨he,by omega⟩
    exact (z59 hN hE'A hA hinj hsub' hcr' hdisp' hk).trans_lt (by norm_num)
lemma z5a {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {r1 r2 r3:SRow (ZMod N)}
 (hsub:∀ r∈({r1,r2,r3}:Finset (SRow (ZMod N))),r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcr:z4 ({r1,r2,r3}:Finset (SRow (ZMod N))))
 (h21:∀ r∈({r1,r2,r3}:Finset (SRow (ZMod N))),#r.1=2∧#r.2=1)
 (h12:r1≠ r2) (h13:r1≠ r3) (h23:r2≠ r3) :
 ∑ x∈r1.1,x - ∑ x∈r1.2,x≠ ∑ x∈r2.1,x - ∑ x∈r2.2,x:=by
 have a:r1∈({r1,r2,r3}:Finset (SRow (ZMod N))):=by simp
 have b:r2∈({r1,r2,r3}:Finset (SRow (ZMod N))):=by simp
 have c:r3∈({r1,r2,r3}:Finset (SRow (ZMod N))):=by simp
 rcases card_eq_one.mp (h21 r1 a).2 with ⟨i,hi⟩;rcases card_eq_one.mp (h21 r2 b).2 with ⟨j,hj⟩;rcases card_eq_one.mp (h21 r3 c).2 with ⟨k,hk⟩;have d:∀ r∈({r1,r2,r3}:Finset (SRow (ZMod N))),∀ s∈({r1,r2,r3}:Finset (SRow (ZMod N))),
  ∀ x:ZMod N,s.2={x}→ r≠ s→ x∈r.1:=fun r hr s hs x hx hne=>by
  rcases (hcr r hr s hs hne).1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;rw[hx,mem_singleton] at z2;exact z2 ▸ z1
 have e:=d r1 a r2 b j hj h12;have f:=d r1 a r3 c k hk h13;have g:=d r2 b r1 a i hi h12.symm;have l:=d r2 b r3 c k hk h23;have m:i≠ j:=fun h=>disjoint_left.mp (hsub r1 a).2.2 (h ▸ e) (hi ▸ Finset.mem_singleton_self i);have n:i≠ k:=fun h=>disjoint_left.mp (hsub r1 a).2.2 (h ▸ f) (hi ▸ Finset.mem_singleton_self i);have o:j≠ k:=fun h=>disjoint_left.mp (hsub r2 b).2.2 (h ▸ l) (hj ▸ Finset.mem_singleton_self j);have p:r1.1={j,k}:=(eq_of_subset_of_card_le
  (fun z hz=>by simp at hz;exact hz.elim (· ▸ e) (· ▸ f)) (by rw[Finset.card_pair o,(h21 r1 a).1])).symm
 have q:r2.1={i,k}:=(eq_of_subset_of_card_le
  (fun z hz=>by simp at hz;exact hz.elim (· ▸ g) (· ▸ l)) (by rw[Finset.card_pair n,(h21 r2 b).1])).symm
 rw[p,hi,q,hj,sum_pair o,sum_pair n,sum_singleton,sum_singleton];intro v;have t:i∈A:=hEA ((hsub r1 a).2.1 (hi ▸ Finset.mem_singleton_self i));have u:j∈A:=hEA ((hsub r2 b).2.1 (hj ▸ Finset.mem_singleton_self j))
 exact m (hinj t u (by linear_combination -v))
lemma z5b {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ) :
 #(F.filter fun r=>#r.1=2∧#r.2=1)≤2:=by
 let S:=F.filter fun r=>#r.1=2∧#r.2=1
 by_contra hgt;have h3:3≤#S:=by dsimp[S];omega
 rcases Finset.exists_subset_card_eq h3 with ⟨T,hTS,hTc⟩;rcases Finset.card_eq_three.mp hTc with ⟨r1,r2,r3,h12,h13,h23,hTeq⟩
 have c:r1∈S:=hTS (by rw[hTeq];simp);have d:r2∈S:=hTS (by rw[hTeq];simp);have h3S:r3∈S:=hTS (by rw[hTeq];simp)
 have e:∀ r∈({r1,r2,r3}:Finset (SRow (ZMod N))),r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2:=
  fun r hr=>hsub r (mem_filter.mp (hTS (hTeq ▸ hr))).1
 have f:z4 ({r1,r2,r3}:Finset (SRow (ZMod N))):=
  fun a ha b hb hne=>hcross a (mem_filter.mp (hTS (hTeq ▸ ha))).1 b (mem_filter.mp (hTS (hTeq ▸ hb))).1 hne
 have g:∀ r∈({r1,r2,r3}:Finset (SRow (ZMod N))),#r.1=2∧#r.2=1:=
  fun r hr=>(mem_filter.mp (hTS (hTeq ▸ hr))).2
 have hd:=z5a hEA hinj e f g h12 h13 h23;exact hd ((hdisp r1 (mem_filter.mp c).1).trans (hdisp r2 (mem_filter.mp d).1).symm)
lemma z5c {α:Type*} [DecidableEq α] {F:Finset (SRow α)}
 (hcr:z4 F) {r1 r2:SRow α} (h1:r1∈F) {i:α} (hi:r1.2={i})
 (h2:r2∈F) (hne:r2≠ r1):i∈r2.1:=by
 rcases (hcr r2 h2 r1 h1 hne).1 with ⟨z,hz⟩;have ⟨z1,z2⟩:=mem_inter.mp hz;rw[hi,mem_singleton] at z2;exact z2 ▸ z1
theorem lemma41_gain1_le {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A)
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hg1:∀ r∈F,#r.1=#r.2+1∧1≤#r.2) :
 #(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧ ∑ r∈F,z5 r≤9 / 32:=by
 have c:=z5b hEA hinj hsub hcross hdisp;refine ⟨c,?_⟩
 let S:=F.filter fun r=>#r.1=2∧#r.2=1
 have d:#S=0∨#S=1∨#S=2:=by change #S≤2 at c;omega
 rcases d with h0 | h1 | h2
 ·
  have e:=z11 hsub hcross
  let Ff:=F.image Prod.swap
  let M:=Ff.filter fun r=>#r.1=2∧#r.2=3
  have l:∀ r∈Ff,2≤#r.1∧3≤#r.2:=fun r hr=>by
   rcases mem_image.mp hr with ⟨s,hs,rfl⟩;have ⟨he,hq⟩:=hg1 s hs
   have m:#s.2≠1:=fun hf =>by
    have:s∈S:=mem_filter.mpr ⟨hs,by omega,hf ⟩
    exact absurd (card_eq_zero.mp h0) (Finset.nonempty_iff_ne_empty.mp ⟨s,this⟩)
   dsimp[Prod.swap];omega
  have n:∀ r∈M,#r.1=2∧#r.2=3∧ ∑ x∈r.1,x - ∑ x∈r.2,x=-δ:=fun r hr=>by
   have ⟨hu,h2,h3⟩:=mem_filter.mp hr;rcases mem_image.mp hu with ⟨s,hs,rfl⟩
   dsimp[Prod.swap] at h2 h3 ⊢;exact ⟨h2,h3,by linear_combination -hdisp s hs⟩
  have o:∀ r∈Ff,r∉M→¬(#r.1=2∧#r.2=3):=fun r hr hnr h23=>
   hnr (mem_filter.mpr ⟨hr,h23⟩)
  have p:=z44 hN hEA hA hinj (filter_subset _ _) e.1 e.2.1 l n (Or.inl o);rw[if_pos o] at p
  have q:∀ r∈Ff,z5 r≤(9 / 32:ℚ)*((if r∈M then (10 / 9:ℚ) else 1)*z6 r):=fun r hr=>by
   rw[z9];by_cases hM:r∈M
   · rw[if_pos hM];have ⟨h2,h3,_⟩:=n r hM
     have t:z8 #r.1 #r.2=5 / 16:=by rw[h2,h3];unfold z8;norm_num [Nat.choose]
     rw[t];have:0≤ z6 r:=by dsimp[z6];positivity
     linarith
   · rw[if_neg hM]
     rcases mem_image.mp hr with ⟨s,hs,rfl⟩;have ⟨he,_⟩:=hg1 s hs;have w:=(l _ hr).1
     have y:#s.2≠2:=fun hh =>hM (mem_filter.mpr ⟨hr,hh,by dsimp[Prod.swap];omega⟩)
     have hp3:3≤#s.2:=by dsimp[Prod.swap] at w y;omega
     have t:z8 #s.2 #s.1≤35 / 128:=by
      rw[he,za];exact z57 hp3
     dsimp[Prod.swap];have:0≤ z6 (s.2,s.1):=by dsimp[z6];positivity
     nlinarith
  have hsum_Ff: ∑ r∈Ff,z5 r≤(9 / 32:ℚ)*((1+1 / 9:ℚ)* ∑ r∈M,z6 r+ ∑ r∈Ff\M,z6 r):=by
   calc _≤ ∑ r∈Ff,(9 / 32:ℚ)*((if r∈M then (10 / 9:ℚ) else 1)*z6 r):=sum_le_sum q
     _ = (9 / 32:ℚ)* ∑ r∈Ff,(if r∈M then (10 / 9:ℚ) else 1)*z6 r:=by rw[← mul_sum]
     _ = _:=by
           congr 1;rw[← Finset.sum_sdiff (filter_subset (fun r=>#r.1=2∧#r.2=3) Ff)]
           have hf: ∑ r∈M,(if r∈M then (10 / 9:ℚ) else 1)*z6 r=(1+1 / 9:ℚ)* ∑ r∈M,z6 r:=by
             rw[mul_sum];exact sum_congr rfl fun r hr=>by rw[if_pos hr];ring
           have hh: ∑ r∈Ff\M,(if r∈M then (10 / 9:ℚ) else 1)*z6 r= ∑ r∈Ff\M,z6 r:=
             sum_congr rfl fun r hr=>by rw[if_neg (mem_sdiff.mp hr).2,one_mul]
           rw[hf,hh];ring
  linarith [e.2.2]
 ·
  rcases card_eq_one.mp h1 with ⟨r1,hSeq⟩
  have hk:r1∈S:=by rw[hSeq];simp
  have hl:=(mem_filter.mp hk).1;have hm:=(mem_filter.mp hk).2;rcases card_eq_one.mp hm.2 with ⟨i,hi⟩
  let F':=F.erase r1
  have hn:∀ r∈F',i∈r.1:=fun r hr=>
   z5c hcross hl hi (qme hr) (mem_erase.mp hr).1
  have ho:∀ r∈F',Disjoint r.2 {i}:=fun r hr=>
   Finset.disjoint_singleton_right.mpr (disjoint_left.mp (hsub r (qme hr)).2.2 (hn r hr))
  have hp:=z10 (E:=E) (S:={i}) (R:=F')
   (fun r hr=>hsub r (qme hr))
   (fun a ha b hb hne=>hcross a (qme ha) b (qme hb) hne)
   ho
  let G:=F'.image fun r=>(r.1\{i},r.2)
  have ht:∀ g∈G,#g.1=#g.2∧2≤#g.1:=fun g hg=>by
   rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have hu:=qme hr;have ⟨he,hq⟩:=hg1 r hu;have hc:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (hn r hr));rw[card_singleton] at hc
   have m:#r.2≠1:=fun hf =>by
    have:r∈S:=mem_filter.mpr ⟨hu,by omega,hf ⟩
    rw[hSeq,mem_singleton] at this;exact (mem_erase.mp hr).1 this
   dsimp only;exact ⟨by omega,by omega⟩
  have hv:∀ g∈G,∑ x∈g.1,x - ∑ x∈g.2,x=δ - i:=fun g hg=>by
   rcases mem_image.mp hg with ⟨r,hr,rfl⟩;have hu:=qme hr;have hs:=Finset.sum_sdiff (singleton_subset_iff.mpr (hn r hr)) (f:=id);rw[sum_singleton] at hs;dsimp[id] at hs;dsimp only;linear_combination hdisp r hu+hs
  have hG_le:=z59 hN (sdiff_subset.trans hEA) hA hinj hp.2.1 hp.2.2 hv ht
  have hw: ∑ r∈F',z5 r=(1 / 2:ℚ)* ∑ g∈G,z5 g:=by
   rw[mul_sum,sum_image hp.1];refine sum_congr rfl fun r hr=>?_;unfold z5;dsimp only;have hc:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (hn r hr));rw[card_singleton] at hc
   rw[show #r.1+#r.2=(#(r.1\{i})+#r.2)+1 by omega,pow_succ];ring
  rw[← Finset.add_sum_erase F z5 hl,z3b hm.1 hm.2,show F.erase r1=F' from rfl,hw];linarith
 ·
  rcases card_eq_two.mp h2 with ⟨r1,r2,hne12,hSeq⟩
  have hk:r1∈S:=by rw[hSeq];simp
  have hx:r2∈S:=by rw[hSeq];simp
  have hl:=(mem_filter.mp hk).1;have hy:=(mem_filter.mp hx).1;have haa:=(mem_filter.mp hk).2;have hab:=(mem_filter.mp hx).2;rcases card_eq_one.mp haa.2 with ⟨i,hi⟩;rcases card_eq_one.mp hab.2 with ⟨j,hj⟩;have hac:j∈r1.1:=z5c hcross hy hj hl hne12;have had:i∈r2.1:=z5c hcross hl hi hy hne12.symm;have hij:i≠ j:=fun h=>disjoint_left.mp (hsub r1 hl).2.2 (h ▸ hac) (hi ▸ Finset.mem_singleton_self i);rcases z41 haa.1 hac with ⟨u,hju,hp1⟩;rcases z41 hab.1 had with ⟨v,hiv,w⟩
  have hiu:i≠ u:=fun h=>disjoint_left.mp (hsub r1 hl).2.2 (hp1 ▸ by simp[h]) (hi ▸ Finset.mem_singleton_self i)
  have hjv:j≠ v:=fun h=>disjoint_left.mp (hsub r2 hy).2.2 (w ▸ by simp[h]) (hj ▸ Finset.mem_singleton_self j)
  have huv:u≠ v:=fun h=>by
   have hd1:=hdisp r1 hl;have hd2:=hdisp r2 hy;rw[hp1,hi,sum_pair hju.symm,sum_singleton] at hd1;rw[w,hj,sum_pair hiv.symm,sum_singleton,← h] at hd2
   exact hij (hinj (hEA ((hsub r1 hl).2.1 (hi ▸ by simp))) (hEA ((hsub r2 hy).2.1 (hj ▸ by simp))) (by linear_combination hd2 - hd1))
  let F':=F\{r1,r2}
  have hai:∀ r∈F',({i,j}:Finset (ZMod N))⊆r.1:=fun r hr=>by
   have hu:=(mem_sdiff.mp hr).1
   have hnr:r≠ r1∧r≠ r2:=by simpa using (mem_sdiff.mp hr).2
   intro z hz;simp only[mem_insert,mem_singleton] at hz;exact hz.elim (· ▸ z5c hcross hl hi hu hnr.1) (· ▸ z5c hcross hy hj hu hnr.2)
  have hak:∀ r∈F',({u,v}:Finset (ZMod N))⊆r.2:=fun r hr=>by
   have hu:=(mem_sdiff.mp hr).1
   have hnr:r≠ r1∧r≠ r2:=by simpa using (mem_sdiff.mp hr).2
   intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl
   · rcases (hcross r1 hl r hu hnr.1.symm).1 with ⟨z,hz' ⟩;have ⟨z1,z2⟩:=mem_inter.mp hz';rw[hp1] at z1;simp at z1
     exact z1.elim (fun h=>absurd (disjoint_left.mp (hsub r hu).2.2 (hai r hr (by simp)) (h ▸ z2)) id) (· ▸ z2)
   · rcases (hcross r2 hy r hu hnr.2.symm).1 with ⟨z,hz' ⟩;have ⟨z1,z2⟩:=mem_inter.mp hz';rw[w] at z1;simp at z1
     exact z1.elim (fun h=>absurd (disjoint_left.mp (hsub r hu).2.2 (hai r hr (by simp)) (h ▸ z2)) id) (· ▸ z2)
  have hal:=z10 (E:=E) (S:=({i,j}:Finset (ZMod N))) (R:=F')
   (fun r hr=>hsub r (mem_sdiff.mp hr).1)
   (fun a ha b hb hne=>hcross a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hne)
   (fun r hr=>disjoint_right.mpr fun z hz=>disjoint_left.mp (hsub r (mem_sdiff.mp hr).1).2.2 (hai r hr hz))
  let G1:=F'.image fun r=>(r.1\{i,j},r.2)
  have ham:=z12 (E:=E\{i,j}) (S:=({u,v}:Finset (ZMod N))) (R:=G1) hal.2.1 hal.2.2
   (fun g hg=>by
    rcases mem_image.mp hg with ⟨r,hr,rfl⟩;exact disjoint_right.mpr fun z hz hzr=>
     disjoint_left.mp (hsub r (mem_sdiff.mp hr).1).2.2 (mem_sdiff.mp hzr).1 (hak r hr hz))
  let G2:=G1.image fun g=>(g.1,g.2\{u,v})
  have hw: ∑ r∈F',z5 r=(1 / 16:ℚ)* ∑ g∈G2,z5 g:=by
   rw[mul_sum,sum_image ham.1,sum_image hal.1];refine sum_congr rfl fun r hr=>?_;unfold z5;dsimp only;have hc1:=card_sdiff_add_card_eq_card (hai r hr);have hc2:=card_sdiff_add_card_eq_card (hak r hr);rw[Finset.card_pair hij] at hc1;rw[Finset.card_pair huv] at hc2
   rw[show #r.1+#r.2=(#(r.1\{i,j})+#(r.2\{u,v}))+4 by omega,pow_add];norm_num
  have hG2_le: ∑ g∈G2,z5 g≤1 / 2:=by
   by_cases has:∃ g0∈G2,g0.1=∅∨g0.2=∅
   · rcases has with ⟨g0,hg0,he⟩
     have hap:=z3d ham.2.2 hg0 he;change G2={g0} at hap;rw[hap,sum_singleton];rcases mem_image.mp hg0 with ⟨g1',hg1',rfl⟩;rcases mem_image.mp hg1' with ⟨r,hr,rfl⟩;have ⟨he',_⟩:=hg1 r (mem_sdiff.mp hr).1;have hc1:=card_sdiff_add_card_eq_card (hai r hr);have hc2:=card_sdiff_add_card_eq_card (hak r hr);rw[Finset.card_pair hij] at hc1;rw[Finset.card_pair huv] at hc2
     exact (z3f (k:=1) (by dsimp only;omega)).trans (by norm_num)
   · push Not at has;exact z2b ham.2.1 (fun g hg=>⟨(has g hg).1,(has g hg).2⟩) ham.2.2
  have haq:({r1,r2}:Finset (SRow (ZMod N)))⊆F:=fun r hr=>by simp at hr;rcases hr with rfl | rfl <;> assumption
  have har:=(Finset.sum_sdiff haq (f:=z5)).symm;rw[sum_pair hne12] at har;rw[har,z3b haa.1 haa.2,z3b hab.1 hab.2,show F\{r1,r2}=F' from rfl,hw];linarith
theorem lemma41_mixed_5_16 {N:ℕ} {A E:Finset (ZMod N)} (hEA:E⊆A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A)
 {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcross:z4 F)
 (hg:∀ r∈F,(#r.1=#r.2+1∧1≤#r.2)∨#r.1=#r.2+2)
 (hdisp2:∃ d1 d2:ZMod N,∀ r∈F,#r.1=2→#r.2=1→
  ∑ x∈r.1,x - ∑ x∈r.2,x=d1∨ ∑ x∈r.1,x - ∑ x∈r.2,x=d2) :
 ∑ r∈F,z5 r≤5 / 16:=by
 by_cases hao:∃ r0∈F,r0.1=∅∨r0.2=∅
 · rcases hao with ⟨r0,hr0,he⟩;rw[z3d hcross hr0 he,sum_singleton]
   have h2:2≤#r0.1+#r0.2:=by rcases hg r0 hr0 with h | h <;> omega
   exact (z3f h2).trans (by norm_num)
 · push Not at hao;have c:∀ r∈F,r.1.Nonempty∧r.2.Nonempty:=fun r hr=>⟨(hao r hr).1,(hao r hr).2⟩
   let S:=F.filter fun r=>#r.1=2∧#r.2=1
   have hS_le2:#S≤2:=by
    by_contra hgt;have h3:3≤#S:=by omega
    rcases Finset.exists_subset_card_eq h3 with ⟨T,hTS,hTc⟩;rcases Finset.card_eq_three.mp hTc with ⟨r1,r2,r3,h12,h13,h23,hTeq⟩
    have d:r1∈S:=hTS (by rw[hTeq];simp);have e:r2∈S:=hTS (by rw[hTeq];simp);have k:r3∈S:=hTS (by rw[hTeq];simp)
    have l:∀ r∈({r1,r2,r3}:Finset (SRow (ZMod N))),r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2:=
     fun r hr=>hsub r (mem_filter.mp (hTS (hTeq ▸ hr))).1
    have m:z4 ({r1,r2,r3}:Finset (SRow (ZMod N))):=
     fun a ha b hb hne' =>hcross a (mem_filter.mp (hTS (hTeq ▸ ha))).1 b (mem_filter.mp (hTS (hTeq ▸ hb))).1 hne'
    have n:∀ r∈({r1,r2,r3}:Finset (SRow (ZMod N))),#r.1=2∧#r.2=1:=
     fun r hr=>(mem_filter.mp (hTS (hTeq ▸ hr))).2
    have o:=z5a hEA hinj l m n h12 h13 h23;have p:=z5a hEA hinj
     (fun s hs=>l s (by simp at hs ⊢;tauto)) (by convert m using 1;ext z;simp;tauto)
     (fun s hs=>n s (by simp at hs ⊢;tauto)) h13 h12 h23.symm
    have q:=z5a hEA hinj
     (fun s hs=>l s (by simp at hs ⊢;tauto)) (by convert m using 1;ext z;simp;tauto)
     (fun s hs=>n s (by simp at hs ⊢;tauto)) h23 h12.symm h13.symm
    rcases hdisp2 with ⟨d1,d2,hd⟩;have h1:=hd r1 (mem_filter.mp d).1 (mem_filter.mp d).2.1 (mem_filter.mp d).2.2;have h2:=hd r2 (mem_filter.mp e).1 (mem_filter.mp e).2.1 (mem_filter.mp e).2.2;have h3:=hd r3 (mem_filter.mp k).1 (mem_filter.mp k).2.1 (mem_filter.mp k).2.2;rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals first | exact o (h1.trans h2.symm) | exact p (h1.trans h3.symm) | exact q (h2.trans h3.symm)
   have t:#S=0∨#S=1∨#S=2:=by omega
   rcases t with h0 | h1 | h2
   · refine zf hsub hcross (by norm_num) fun r hr=>?_
     rcases hg r hr with ⟨he,hq⟩ | he
     · have hq_ge2:2≤#r.2:=by
        by_contra hlt;have:r∈S:=mem_filter.mpr ⟨hr,by omega,by omega⟩
        exact absurd (card_eq_zero.mp h0) (Finset.nonempty_iff_ne_empty.mp ⟨r,this⟩)
       rw[he];by_cases ho:#r.2=2
       · rw[ho];unfold z8;norm_num [Nat.choose]
       · exact (z57 (by omega)).trans (by norm_num)
     · have w:1≤#r.2:=card_pos.mpr (c r hr).2
       rw[he];exact (z58 w).trans (by norm_num)
   · rcases card_eq_one.mp h1 with ⟨r1,hSeq⟩
     have y:r1∈S:=by rw[hSeq];simp
     have hf:=(mem_filter.mp y).1;have hh:=(mem_filter.mp y).2;rcases card_eq_one.mp hh.2 with ⟨i,hi⟩
     let F':=F.erase r1
     have hk:∀ r∈F',i∈r.1:=fun r hr=>
      z5c hcross hf hi (qme hr) (mem_erase.mp hr).1
     have hl:=z10 (E:=E) (S:={i}) (R:=F')
      (fun r hr=>hsub r (qme hr))
      (fun a ha b hb hne' =>hcross a (qme ha) b (qme hb) hne')
      (fun r hr=>Finset.disjoint_singleton_right.mpr (disjoint_left.mp (hsub r (qme hr)).2.2 (hk r hr)))
     have hm: ∑ r∈F',z5 r=(1 / 2:ℚ)* ∑ g∈F'.image (fun r=>(r.1\{i},r.2)),z5 g:=by
      rw[mul_sum,sum_image hl.1];refine sum_congr rfl fun r hr=>?_;unfold z5;dsimp only;have hc:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (hk r hr));rw[card_singleton] at hc
      rw[show #r.1+#r.2=(#(r.1\{i})+#r.2)+1 by omega,pow_succ];ring
     have hG_le: ∑ g∈F'.image (fun r=>(r.1\{i},r.2)),z5 g≤3 / 8:=
      z2c hl.2.1 (fun g hg' =>by
       rcases mem_image.mp hg' with ⟨r,hr,rfl⟩;have hn:=qme hr;have hc:=card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (hk r hr));rw[card_singleton] at hc;rcases hg r hn with ⟨he,_⟩ | he
       · have ho:2≤#r.2:=by
          by_contra hlt;have:r∈S:=mem_filter.mpr ⟨hn,by omega,by omega⟩
          rw[hSeq,mem_singleton] at this;exact (mem_erase.mp hr).1 this
         dsimp only;exact ⟨card_pos.mp (by omega),(c r hn).2,by omega⟩
       · have hq1:=card_pos.mpr (c r hn).2
         dsimp only;exact ⟨card_pos.mp (by omega),(c r hn).2,by omega⟩) hl.2.2
     rw[← Finset.add_sum_erase F z5 hf,z3b hh.1 hh.2,show F.erase r1=F' from rfl,hm];linarith
   · rcases card_eq_two.mp h2 with ⟨r1,r2,hne12,hSeq⟩
     have y:r1∈S:=by rw[hSeq];simp
     have ht:r2∈S:=by rw[hSeq];simp
     have hf:=(mem_filter.mp y).1;have hu:=(mem_filter.mp ht).1;have hv:=(mem_filter.mp y).2;have hw:=(mem_filter.mp ht).2;rcases card_eq_one.mp hv.2 with ⟨i,hi⟩;rcases card_eq_one.mp hw.2 with ⟨j,hj⟩;have hx:j∈r1.1:=z5c hcross hu hj hf hne12;have hy:i∈r2.1:=z5c hcross hf hi hu hne12.symm;have hij:i≠ j:=fun h=>disjoint_left.mp (hsub r1 hf).2.2 (h ▸ hx) (hi ▸ Finset.mem_singleton_self i);rcases z41 hv.1 hx with ⟨u,hju,hp1⟩;rcases z41 hw.1 hy with ⟨v,hiv,hp2⟩
     let F':=F\{r1,r2}
     have hab:∀ r∈F',({i,j}:Finset (ZMod N))⊆r.1:=fun r hr=>by
      have hn:=(mem_sdiff.mp hr).1
      have hnr:r≠ r1∧r≠ r2:=by simpa using (mem_sdiff.mp hr).2
      intro z hz;simp only[mem_insert,mem_singleton] at hz;exact hz.elim (· ▸ z5c hcross hf hi hn hnr.1) (· ▸ z5c hcross hu hj hn hnr.2)
     have had:∀ r∈F',({u,v}:Finset (ZMod N))⊆r.2:=fun r hr=>by
      have hn:=(mem_sdiff.mp hr).1
      have hnr:r≠ r1∧r≠ r2:=by simpa using (mem_sdiff.mp hr).2
      intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl
      · rcases (hcross r1 hf r hn hnr.1.symm).1 with ⟨z,hz' ⟩;have ⟨z1,z2⟩:=mem_inter.mp hz';rw[hp1] at z1;simp at z1
        exact z1.elim (fun h=>absurd (disjoint_left.mp (hsub r hn).2.2 (hab r hr (by simp)) (h ▸ z2)) id) (· ▸ z2)
      · rcases (hcross r2 hu r hn hnr.2.symm).1 with ⟨z,hz' ⟩;have ⟨z1,z2⟩:=mem_inter.mp hz';rw[hp2] at z1;simp at z1
        exact z1.elim (fun h=>absurd (disjoint_left.mp (hsub r hn).2.2 (hab r hr (by simp)) (h ▸ z2)) id) (· ▸ z2)
     have hae:=z10 (E:=E) (S:=({i,j}:Finset (ZMod N))) (R:=F')
      (fun r hr=>hsub r (mem_sdiff.mp hr).1)
      (fun a ha b hb hne' =>hcross a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hne')
      (fun r hr=>disjoint_right.mpr fun z hz=>disjoint_left.mp (hsub r (mem_sdiff.mp hr).1).2.2 (hab r hr hz))
     let G1:=F'.image fun r=>(r.1\{i,j},r.2)
     have haf:=z12 (E:=E\{i,j}) (S:=({u,v}:Finset (ZMod N))) (R:=G1) hae.2.1 hae.2.2
      (fun g hg' =>by rcases mem_image.mp hg' with ⟨r,hr,rfl⟩;exact disjoint_right.mpr fun z hz h2=>disjoint_left.mp (hsub r (mem_sdiff.mp hr).1).2.2 (mem_sdiff.mp h2).1 (had r hr hz))
     let G2:=G1.image fun g=>(g.1,g.2\{u,v})
     have hag:∀ r∈F',1≤#(r.1\{i,j})+#(r.2\{u,v}):=fun r hr=>by
      have hn:=(mem_sdiff.mp hr).1
      have hnr:r≠ r1∧r≠ r2:=by simpa using (mem_sdiff.mp hr).2
      have hc1:=card_sdiff_add_card_eq_card (hab r hr);have hc2:=card_sdiff_add_card_eq_card (had r hr);rw[Finset.card_pair hij] at hc1;by_cases huv:u=v
      · have haj:#({u,v}:Finset (ZMod N))=1:=by rw[huv,Finset.pair_eq_singleton,card_singleton]
        rw[haj] at hc2
        by_contra h0';have:#(r.1\{i,j})=0∧#(r.2\{u,v})=0:=by omega
        have:#r.1=2∧#r.2=1:=by omega
        have:r∈S:=mem_filter.mpr ⟨hn,this⟩
        rw[hSeq] at this;simp at this;exact this.elim hnr.1 hnr.2
      · rw[Finset.card_pair huv] at hc2
        rcases hg r hn with ⟨he,_⟩ | he <;> omega
     have hG2_le: ∑ g∈G2,z5 g≤1 / 2:=by
      by_cases haq:∃ g0∈G2,g0.1=∅∨g0.2=∅
      · rcases haq with ⟨g0,hg0,he⟩
        have hak:=z3d haf.2.2 hg0 he;change G2={g0} at hak;rw[hak,sum_singleton];rcases mem_image.mp hg0 with ⟨g1,hg1,rfl⟩;rcases mem_image.mp hg1 with ⟨r,hr,rfl⟩
        exact (z3f (hag r hr)).trans (by norm_num)
      · push Not at haq;exact z2b haf.2.1 (fun g hg' =>⟨(haq g hg').1,(haq g hg').2⟩) haf.2.2
     have hm: ∑ r∈F',z5 r≤(1 / 8:ℚ)* ∑ g∈G2,z5 g:=by
      rw[mul_sum,sum_image haf.1,sum_image hae.1];refine sum_le_sum fun r hr=>?_;have hc1:=card_sdiff_add_card_eq_card (hab r hr);have hc2:=card_sdiff_add_card_eq_card (had r hr)
      have hal:3≤#({i,j}:Finset (ZMod N))+#({u,v}:Finset (ZMod N)):=by
       rw[Finset.card_pair hij]
       have:1≤#({u,v}:Finset (ZMod N)):=card_pos.mpr ⟨u,by simp⟩
       omega
      unfold z5;dsimp only
      rw[show #r.1+#r.2=(#(r.1\{i,j})+#(r.2\{u,v}))+(#({i,j}:Finset (ZMod N))+#({u,v}:Finset (ZMod N))) by omega,pow_add]
      have hp:(8:ℚ)≤(2:ℚ)^(#({i,j}:Finset (ZMod N))+#({u,v}:Finset (ZMod N))):=by
       calc (8:ℚ)=(2:ℚ)^3:=by norm_num
         _≤ _:=pow_le_pow_right₀ (by norm_num) hal
      have hd:1 / ((2:ℚ)^(#(r.1\{i,j})+#(r.2\{u,v}))*(2:ℚ)^(#({i,j}:Finset (ZMod N))+#({u,v}:Finset (ZMod N))))≤
       1 / ((2:ℚ)^(#(r.1\{i,j})+#(r.2\{u,v}))*8):=
       one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hp (by positivity))
      rw[show (1 / 8:ℚ)*(1 / (2:ℚ)^(#(r.1\{i,j})+#(r.2\{u,v})))=
       1 / ((2:ℚ)^(#(r.1\{i,j})+#(r.2\{u,v}))*8) by ring]
      exact hd
     have ham:({r1,r2}:Finset (SRow (ZMod N)))⊆F:=fun r hr=>by simp at hr;rcases hr with rfl | rfl <;> assumption
     have han:=(Finset.sum_sdiff ham (f:=z5)).symm;rw[sum_pair hne12] at han;rw[han,z3b hv.1 hv.2,z3b hw.1 hw.2,show F\{r1,r2}=F' from rfl];linarith
end H3_SEC

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R3_H2_R1.H3 :=
by
  intro hprem N hN A E hEA hA hinj F hsub hcross
  haveI : Fact (∀{N:ℕ}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→let rm (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/(2:ℚ)^(#r.1+#r.2);let rc (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/(Nat.choose (#r.1+#r.2) #r.1:ℚ);(∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→(∀ r∈F,#r.1=#r.2∧3≤#r.1)→∑ r∈F,rm r≤2555/9792)∧(∀ d:ZMod N,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→(∀ r∈F,#r.1=#r.2∧2≤#r.1)→2≤#(F.filter fun r=>#r.1=2)→∑ r∈F,rm r≤1/4)∧(∀ M⊆F,(∀ r∈F,2≤#r.1∧3≤#r.2)→∀ d:ZMod N,(∀ r∈M,#r.1=2∧#r.2=3∧∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3))∨∃ e:ZMod N,∀ r∈F,r∉M→#r.1=2→#r.2=3→∑ x∈r.1,x-∑ x∈r.2,x=e)→(1+(if ∀ r∈F,r∉M→¬(#r.1=2∧#r.2=3) then (1/9:ℚ) else 2/27))*∑ r∈M,rc r+∑ r∈F\M,rc r≤1)) := ⟨hprem⟩
  dsimp only
  refine ⟨fun _ => perm_cost_le_one hsub hcross,
          fun hg hdisp2 => lemma41_mixed_5_16 hEA hinj hsub hcross hg hdisp2,
          fun d hdisp => ⟨fun hbal => lemma41_balanced_lt_third hN hEA hA hinj hsub hcross hdisp hbal,
                          fun hbal hm2 => m2_eq_one_le hN hEA hA hinj hsub hcross hdisp hbal hm2,
                          fun hg1 => lemma41_gain1_le hN hEA hA hinj hsub hcross hdisp hg1⟩⟩
