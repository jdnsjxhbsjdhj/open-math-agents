import OMAReductions.R_Arxiv_2607_08366_min_modulus_R3_H3_R1_H4_R1_H1_R1
open Finset
open scoped Classical
open Arxiv.«2607.08366»
private abbrev qme:=@mem_of_mem_erase
private abbrev qba:=@Bool.and_eq_true
private abbrev qmc:=@List.map_cons
private abbrev qsc:=@List.sum_cons
private abbrev mf:=@mem_filter
private abbrev qmp:=@mem_powersetCard
private abbrev dq:=@decide_eq_true_eq
private abbrev dl:=@disjoint_left
private abbrev me:=@Finset.mem_erase
private abbrev ms:=@Finset.mem_singleton
private abbrev es:=@Finset.erase_subset
private abbrev mo:=@Finset.mem_offDiag
private abbrev mi:=@Finset.mem_image
private abbrev mn:=@Finset.mem_insert
private abbrev mu:=@Finset.mem_union
private abbrev csa:=@Finset.card_sdiff_add_card_eq_card
private abbrev sad:=@Finset.sum_add_distrib
private abbrev clc:=@Finset.card_le_card
private abbrev sct:=@Finset.sum_const
private abbrev ssn:=@Finset.sum_singleton
private abbrev cp:=@Finset.card_pos
private abbrev cez:=@Finset.card_eq_zero
private abbrev sds:=@Finset.sdiff_subset
private abbrev cud:=@Finset.card_union_of_disjoint
private abbrev cin:=@Finset.card_insert_of_notMem
private abbrev msd:=@Finset.mem_sdiff
private abbrev msg:=@Finset.mem_sigma
private abbrev ce1:=@Finset.card_eq_one
private abbrev fsu:=@Finset.filter_subset
private abbrev mpw:=@Finset.mem_powerset
private abbrev cem:=@Finset.card_erase_of_mem
private abbrev itf:=@ite_false
private abbrev itt:=@ite_true
private abbrev ari:=@and_iff_right_iff_imp
private abbrev bft:=@Bool.false_eq_true
private abbrev qbot:=@Bool.or_eq_true
private abbrev mcl:=@List.map_congr_left
private abbrev nco:=@Nat.cast_ofNat
private abbrev ccs:=@Classical.choose_spec
private abbrev nne2:=@Finset.not_nonempty_iff_eq_empty
private abbrev ms2:=@Finset.mem_singleton_self
private abbrev as2:=@Finset.add_sum_erase
private abbrev is2:=@Finset.insert_subset
private abbrev mi2:=@Finset.mem_image_of_mem
private abbrev sbl:=@Finset.sum_boole
private abbrev nca:=@Nat.cast_add
private abbrev za0:=@zero_add
private abbrev oR:=@Or.inr
private abbrev oL:=@Or.inl
def z0 {M:ℕ} (A S:Finset (ZMod M)) (b a:ZMod M):Bool:=
 decide (∃ W⊆A.erase a,#W=#(S.erase b)∧
  2*b+ ∑ x∈S.erase b,x=2*a+ ∑ x∈W,x)
lemma z1 {N:ℕ} {A S:Finset (ZMod N)} (hA:IsValidMod A)
 (hS:S⊆A) (m:ZMod N→ℕ)
 (hm_card: ∑ x∈A,m x=#S)
 (hm_sum: ∑ x∈A,(m x:ZMod N)*x= ∑ x∈S,x) :
 ∀ x∈A,m x=if x∈S then 1 else 0:=by
 classical
 let m':ZMod N→ℕ:=fun x=>m x+if x∈A\S then 1 else 0
 have h1: ∑ x∈A,(if x∈A\S then 1 else 0)=#(A\S):=by
  rw[sbl,Nat.cast_id];congr 1;ext x;simp only[mf,ari];exact fun hx=>(msd.mp hx).1
 have a: ∑ x∈A,m' x=#A:=by
  rw[show ∑ x∈A,m' x=(∑ x∈A,m x)+(∑ x∈A,if x∈A\S then 1 else 0) from
   sad,hm_card,h1,card_sdiff_of_subset hS]
  have:=clc hS;omega
 have h2: ∑ x∈A,((if x∈A\S then 1 else 0:ℕ):ZMod N)*x= ∑ x∈A\S,x:=by
  calc ∑ x∈A,((if x∈A\S then 1 else 0:ℕ):ZMod N)*x
      = ∑ x∈A,if x∈A\S then x else 0:=sum_congr rfl fun x _ => by split_ifs <;> simp
    _ = ∑ x∈A.filter (·∈A\S),x:=(sum_filter _ _).symm
    _ = ∑ x∈A\S,x:=by
        congr 1;ext x;simp only[mf,ari];exact fun hx=>(msd.mp hx).1
 have b: ∑ x∈A,(m' x:ZMod N)*x= ∑ x∈A,x:=by
  calc ∑ x∈A,(m' x:ZMod N)*x
      =(∑ x∈A,(m x:ZMod N)*x)+
          ∑ x∈A,((if x∈A\S then 1 else 0:ℕ):ZMod N)*x:=by
          rw[← sad]
          refine sum_congr rfl fun x _ => by simp only[m'];push_cast;ring
    _ = ∑ x∈S,x+ ∑ x∈A\S,x:=by rw[hm_sum,h2]
    _ = ∑ x∈A\S,x+ ∑ x∈S,x:=add_comm _ _
    _ = ∑ x∈A,x:=sum_sdiff hS
 have c:=hA m' a b;intro x hx;have d:=c x hx;simp only[m'] at d;by_cases e:x∈S
 · have:x∉A\S:=fun h=>(msd.mp h).2 e;simp only[this,itf,add_zero] at d;simpa[e] using d
 · have:x∈A\S:=msd.mpr ⟨hx,e⟩;simp only[this,itt] at d;simp only[e,itf];omega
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
     simp[m,ha,S,card_pair hne]
    have h: ∑ x∈A,(m x:ZMod N)*x= ∑ x∈S,x:=by
     simp[m,ha,S,sum_pair hne,two_mul,hsum]
    have j:=z1 hA f m g h a ha;simp only[m,itt] at j;split_ifs at j <;> omega
   subst e
   have k:a=c:=hinj ha hc (by simpa[two_mul] using hsum)
   exact oL ⟨k,k⟩
 · let S:Finset (ZMod N):={a,b}
   have f:S⊆A:=by intro x hx;simp[S] at hx;rcases hx with rfl | rfl <;> assumption
   let m:ZMod N→ℕ:=fun x=>(if x=c then 1 else 0)+(if x=d then 1 else 0)
   have g: ∑ x∈A,m x=#S:=by
    simp only[m,sad,Finset.sum_ite_eq',hc,hd,itt,S,
     card_pair s]
   have h: ∑ x∈A,(m x:ZMod N)*x= ∑ x∈S,x:=by
    simp only[m,nca,add_mul,sad]
    have l: ∑ x∈A,((if x=c then 1 else 0:ℕ):ZMod N)*x=c:=by simp[hc]
    have n: ∑ x∈A,((if x=d then 1 else 0:ℕ):ZMod N)*x=d:=by simp[hd]
    rw[l,n,sum_pair s,hsum]
   have j:=z1 hA f m g h;have o:=j c hc
   have p:c∈S:=by
    by_contra hnot
    simp only[m,hnot,itt,itf] at o;omega
   have q:=j d hd
   have r:d∈S:=by
    by_contra hnot
    simp only[m,hnot,itt,itf] at q;omega
   simp only[S,mn,ms] at p r;rcases p with rfl | rfl <;> rcases r with rfl | rfl
   · simp only[m,itt,S,mn,ms,true_or] at o;norm_num at o
   · exact oL ⟨rfl,rfl⟩
   · exact oR ⟨rfl,rfl⟩
   · simp only[m,itt,S,mn,ms,or_true] at o;norm_num at o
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
   have h1:r.1\S=r'.1\S:=(Prod.mk.inj heq).1;have h2:r.2=r'.2:=(Prod.mk.inj heq).2;have ⟨⟨x,hx⟩,_⟩:=hcr r hr r' hr' hne;rw[mem_inter] at hx;have a:x∉S:=dl.mp (hno r' hr') hx.2;have b:x∈r'.1:=(msd.mp (h1 ▸ msd.mpr ⟨hx.1,a⟩)).1;exact dl.mp (hsub r' hr').2.2 b (h2 ▸ hx.2)
 · intro s hs
   rcases mi.mp hs with ⟨r,hr,rfl⟩;refine ⟨Finset.sdiff_subset_sdiff (hsub r hr).1 Subset.rfl,?_,
    (hsub r hr).2.2.mono_left sds⟩
   intro x hx;exact msd.mpr ⟨(hsub r hr).2.1 hx,dl.mp (hno r hr) hx⟩
 · intro s hs s' hs' hne
   rcases mi.mp hs with ⟨r,hr,rfl⟩;rcases mi.mp hs' with ⟨r',hr',rfl⟩
   have c:r≠ r':=fun h=>hne (by subst h;rfl)
   have ⟨⟨x,hx⟩,⟨y,hy⟩⟩:=hcr r hr r' hr' c;rw[mem_inter] at hx hy;refine ⟨⟨x,mem_inter.mpr ⟨msd.mpr ⟨hx.1,
    dl.mp (hno r' hr') hx.2⟩,hx.2⟩⟩,
    ⟨y,mem_inter.mpr ⟨msd.mpr ⟨hy.1,
     dl.mp (hno r hr) hy.2⟩,hy.2⟩⟩⟩
lemma z9 {α:Type*} [DecidableEq α] {E:Finset α} {R:Finset (SRow α)}
 (hsub:∀ r∈R,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)
 (hcr:z3 R) :
 (∀ s∈R.image Prod.swap,s.1⊆E∧s.2⊆E∧Disjoint s.1 s.2)∧
 z3 (R.image Prod.swap)∧
 ∑ s∈R.image Prod.swap,z4 s= ∑ r∈R,z4 r:=by
 refine ⟨?_,?_,?_⟩
 · intro s hs;rcases mi.mp hs with ⟨r,hr,rfl⟩;exact ⟨(hsub r hr).2.1,(hsub r hr).1,(hsub r hr).2.2.symm⟩
 · intro s hs s' hs' hne
   rcases mi.mp hs with ⟨r,hr,rfl⟩;rcases mi.mp hs' with ⟨r',hr',rfl⟩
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
  rcases mi.mp hs with ⟨r,hr,rfl⟩;exact hno r hr
 have ⟨hinj_f,hsub_s,hcr_s⟩:=z8 hsub_f hcr_f a;refine ⟨?_,?_,?_⟩
 · intro r hr r' hr' heq;have h1:=hinj_f (mi2 _ hr) (mi2 _ hr')
    (by simpa[Prod.swap] using congrArg Prod.swap heq)
   exact Prod.swap_injective h1
 · intro s hs
   rcases mi.mp hs with ⟨r,hr,rfl⟩;have hm:(r.2\S,r.1)∈(R.image Prod.swap).image (fun p=>(p.1\S,p.2)):=
    mi.mpr ⟨r.swap,mi2 _ hr,rfl⟩
   have b:=hsub_s _ hm;exact ⟨b.2.1,b.1,b.2.2.symm⟩
 · intro s hs s' hs' hne
   rcases mi.mp hs with ⟨r,hr,rfl⟩;rcases mi.mp hs' with ⟨r',hr',rfl⟩;have hm:(r.2\S,r.1)∈(R.image Prod.swap).image (fun p=>(p.1\S,p.2)):=
    mi.mpr ⟨r.swap,mi2 _ hr,rfl⟩
   have c:(r'.2\S,r'.1)∈(R.image Prod.swap).image (fun p=>(p.1\S,p.2)):=
    mi.mpr ⟨r'.swap,mi2 _ hr',rfl⟩
   have d:(r.2\S,r.1)≠(r'.2\S,r'.1):=fun h=>
    hne (by simpa[Prod.swap] using congrArg Prod.swap h)
   have ⟨h1,h2⟩:=hcr_s _ hm _ c d
   exact ⟨by simpa[inter_comm] using h2,by simpa[inter_comm] using h1⟩
def dom {M:ℕ} (A:Finset (ZMod M)) (c:ZMod M):Finset (ZMod M):=
 A.filter fun x=>2*x - c∈A
def outSet {M:ℕ} (A:Finset (ZMod M)) (c:ZMod M):Finset (ZMod M):=
 (dom A c).image fun x=>2*x - c
lemma zb {M:ℕ} {A:Finset (ZMod M)} (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 (c:ZMod M):#(outSet A c)=#(dom A c):=by
 refine card_image_of_injOn fun x hx y hy he=>?_;have a:x∈A:=(mf.mp hx).1;have b:y∈A:=(mf.mp hy).1
 exact hinj a b (by linear_combination he)
lemma zc {r j:ℕ} (hj:2≤ j) (hjr:j≤ r) :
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
def oA {M:ℕ} (A:Finset (ZMod M)) (b a:ZMod M):Finset (ZMod M):=
 A.filter fun u=>u≠ b∧u≠ a∧∃ c∈A,c≠ b∧c≠ a∧c≠ u∧2*b+u=2*c+a
def zd {M:ℕ} (A:Finset (ZMod M)) (b a:ZMod M):Prop:=
 ∃ u∈(A.erase b).erase a,∃ v∈(A.erase b).erase a,u≠ v∧2*b+u=2*a+v
section MED_SEC
variable [hss_m:Fact (∀{N},0< N→∀{A E:Finset (ZMod N)},E⊆A→ IsValidMod A→ Set.InjOn (fun x:ZMod N=>2*x) A→ let S:=Finset (ZMod N);∀{F:Finset (S×S)},(∀ r∈F,r.1∪r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠ s→0<#(r.1∩s.2)∧0<#(s.1∩r.2))→ let t (r:S×S):=#r.1+#r.2;let w r:=(1:ℚ)/2^t r;let k:=#(F.filter fun r=>#r.1=2);let Q:= ∑ r∈F,w r;((∀ r∈F,0< t r)→ ∑ r∈F,(1:ℚ)/(t r).choose #r.1≤1)∧∀ d,(∀ r∈F,∑ x∈r.1,x- ∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→ Q<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→ k≤3∧Q≤67/256∧Q+(3/512:ℚ)*k≤137/512)∧((∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧Q≤9/32))]
lemma ze {N:ℕ} {E:Finset (ZMod N)} {F:Finset (SRow (ZMod N))}
 (h:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2):∀ r∈F,r.1∪r.2⊆E∧Disjoint r.1 r.2:=
 fun r hr=>⟨union_subset (h r hr).1 (h r hr).2.1,(h r hr).2.2⟩
lemma zf {N:ℕ} {F:Finset (SRow (ZMod N))} (h:z3 F) :
 ∀ r∈F,∀ s∈F,r≠ s→0<#(r.1∩s.2)∧0<#(s.1∩r.2):=
 fun r hr s hs hne=>⟨cp.mpr (h r hr s hs hne).1,cp.mpr (h r hr s hs hne).2⟩
lemma vQ {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z3 F) :
 ∑ r∈F,z5 r≤1:=by
 by_cases a:∀ r∈F,r.1.Nonempty∨r.2.Nonempty
 · exact (hss_m.out hN hEA hA hinj (ze hsub) (zf hcross)).1 (fun r hr=>by
    rcases a r hr with h | h
    · exact Nat.add_pos_left (cp.mpr h) _
    · exact Nat.add_pos_right _ (cp.mpr h))
 · push_neg at a;rcases a with ⟨r0,hr0,h1,h2⟩
   have hF:F={r0}:=ext fun s=>⟨fun hs=>by
    rw[ms];by_contra hne';have hx:=(hcross r0 hr0 s hs (Ne.symm hne')).1;rw[h1,Finset.empty_inter] at hx;exact not_nonempty_empty hx,
    fun hs=>ms.mp hs ▸ hr0⟩
   rw[hF,ssn];unfold z5;simp[h1,h2]
lemma wB {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z3 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hbal:∀ r∈F,#r.1=#r.2∧1≤#r.1): ∑ r∈F,z4 r<1 / 3:=
 ((hss_m.out hN hEA hA hinj (ze hsub) (zf hcross)).2 δ hdisp).1 hbal
lemma vH {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z3 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hbal:∀ r∈F,#r.1=#r.2∧2≤#r.1) :
 #(F.filter fun r=>#r.1=2)≤3∧ ∑ r∈F,z4 r≤67 / 256∧
 ∑ r∈F,z4 r+(3 / 512:ℚ)*#(F.filter fun r=>#r.1=2)≤67 / 256+3 / 512:=by
 have h:=((hss_m.out hN hEA hA hinj (ze hsub) (zf hcross)).2 δ hdisp).2.1 hbal
 exact ⟨h.1,h.2.1,by simpa only[z4,show (137 / 512:ℚ)=67 / 256+3 / 512 by norm_num] using h.2.2⟩
lemma bal_m1_m {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z3 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hbal:∀ r∈F,#r.1=#r.2∧2≤#r.1): ∑ r∈F,z4 r≤67 / 256:=
 (vH hN hEA hA hinj hsub hcross hdisp hbal).2.1
lemma w2 {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z3 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hg1:∀ r∈F,#r.1=#r.2+1∧1≤#r.2) :
 #(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧ ∑ r∈F,z4 r≤9 / 32:=
 ((hss_m.out hN hEA hA hinj (ze hsub) (zf hcross)).2 δ hdisp).2.2 hg1
lemma vW {M:ℕ} {A S:Finset (ZMod M)} (hSA:S⊆A) :
 ∑ z∈A,(if z∈S then 1 else 0:ℕ)=#S:=by
 rw[sbl,Nat.cast_id];congr 1;ext z;simp only[mf];exact ⟨fun h=>h.2,fun h=>⟨hSA h,h⟩⟩
lemma vU {M:ℕ} {A S:Finset (ZMod M)} (hSA:S⊆A) :
 ∑ z∈A,((if z∈S then 1 else 0:ℕ):ZMod M)*z= ∑ z∈S,z:=by
 calc ∑ z∈A,((if z∈S then 1 else 0:ℕ):ZMod M)*z
     = ∑ z∈A,if z∈S then z else 0:=sum_congr rfl fun z _ => by split_ifs <;> simp
   _ = ∑ z∈A.filter (·∈S),z:=(sum_filter _ _).symm
   _ = ∑ z∈S,z:=by
       refine sum_congr ?_ fun _ _ => rfl;ext z;simp only[mf];exact ⟨fun h=>h.2,fun h=>⟨hSA h,h⟩⟩
def fE {M:ℕ} (A:Finset (ZMod M)) (b a:ZMod M):Finset (SRow (ZMod M)):=
 (A.powerset.product A.powerset).filter fun r=>
  Disjoint r.1 r.2∧r.1.Nonempty∧#r.1=#r.2∧2*b+ ∑ x∈r.1,x=2*a+ ∑ x∈r.2,x
def eT {M:ℕ} [DecidableEq (ZMod M)] (b a:ZMod M) (r:SRow (ZMod M)):ℕ:=
 (if b∈r.1 then 1 else 0)+(if a∈r.2 then 1 else 0)
def hX {M:ℕ} (A:Finset (ZMod M)) (b a:ZMod M):Finset (SRow (ZMod M)):=
 (fE A b a).filter fun r=>2≤#r.1
def mE {M:ℕ} (A:Finset (ZMod M)) (b a:ZMod M):Finset (SRow (ZMod M)):=
 (fE A b a).filter fun r=>#r.1=1
noncomputable def mT {M:ℕ} (A:Finset (ZMod M)) (b a:ZMod M):ℤ:=
 if h:(mE A b a).Nonempty then (eT b a (Classical.choose h):ℤ) else -1
def pJ {M:ℕ} (A:Finset (ZMod M)) (b a:ZMod M):ℤ:=
 if (oA A b a).Nonempty∧(oA A a b).Nonempty then -2
 else (#(oA A b a)+#(oA A a b):ℤ)
lemma vg {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 {r:SRow (ZMod M)} (hr:r∈fE A b a):b∉r.2∧a∉r.1:=by
 have ⟨hpr,hdis,_,hlen,hsum⟩:=mf.mp hr;have c:=mpw.mp (mem_product.mp hpr).1;have d:=mpw.mp (mem_product.mp hpr).2;have e:∀ b a:ZMod M,b∈A→ a∈A→ b≠ a→∀ P Q:Finset (ZMod M),
  P⊆A→ Q⊆A→ Disjoint P Q→#P=#Q→2*b+ ∑ x∈P,x=2*a+ ∑ x∈Q,x→ b∉Q:=by
  intro b a hbA haA hba P Q hPA hQA hdis hlen hsum hbQ;have f:b∉P:=fun h=>dl.mp hdis h hbQ;have g:insert b P⊆A:=is2 hbA hPA
  let m:ZMod M→ℕ:=fun z=>(if z∈Q.erase b then 1 else 0)+(if z=a then 2 else 0)
  have j: ∑ z∈A,m z=#(insert b P):=by
   rw[sad,vW ((es _ _).trans hQA),
    show ∑ z∈A,(if z=a then 2 else 0)=2 by simp[haA],
    cem hbQ,cin f]
   have:=cp.mpr ⟨b,hbQ⟩;omega
  have k: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈insert b P,z:=by
   have l: ∑ z∈A,(m z:ZMod M)*z=
    (∑ z∈A,((if z∈Q.erase b then 1 else 0:ℕ):ZMod M)*z)+
    ∑ z∈A,if z=a then (2:ZMod M)*z else 0:=by
    rw[← sad];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
   have n:=as2 Q id hbQ;dsimp[id] at n;rw[l,vU ((es _ _).trans hQA),
    show ∑ z∈A,(if z=a then (2:ZMod M)*z else 0)=2*a by simp[haA],
    sum_insert f]
   linear_combination n - hsum
  have o:=z1 hA g m j k a haA;dsimp[m] at o;simp only[itt] at o;split_ifs at o <;> omega
 exact ⟨e b a hbA haA hba r.1 r.2 c d hdis hlen hsum,
  e a b haA hbA hba.symm r.2 r.1 d c hdis.symm hlen.symm hsum.symm⟩
lemma v7 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a) :
 (∀ r∈fE A b a,r.1⊆A∧r.2⊆A∧Disjoint r.1 r.2∧
  ∑ x∈r.1,x - ∑ x∈r.2,x=2*(a - b)∧#r.1=#r.2∧1≤#r.1∧
  eT b a r≤2∧2*#r.1+2 - eT b a r≤#A)∧
 z3 (fE A b a)∧
 #(mE A b a)≤1:=by
 have c:∀ r∈fE A b a,r.1⊆A∧r.2⊆A∧Disjoint r.1 r.2∧
  ∑ x∈r.1,x - ∑ x∈r.2,x=2*(a - b)∧#r.1=#r.2∧1≤#r.1∧
  eT b a r≤2∧2*#r.1+2 - eT b a r≤#A:=by
  intro r hr;have ⟨hpr,hdis,hne,hlen,hsum⟩:=mf.mp hr;have d:=mpw.mp (mem_product.mp hpr).1;have e:=mpw.mp (mem_product.mp hpr).2;have ⟨hb_nQ,ha_nP⟩:=vg hA hbA haA hba hr
  have f:eT b a r≤2:=by unfold eT;split_ifs <;> omega
  have g:2*#r.1+2 - eT b a r≤#A:=by
   have j:r.1∪r.2∪{b,a}⊆A:=
    union_subset (union_subset d e) (fun x hx=>by simp at hx;rcases hx with rfl | rfl <;> assumption)
   have hc:=clc j;have hiu:=card_union_add_card_inter (r.1∪r.2) {b,a};have hu1:=cud hdis;have k:#({b,a}:Finset (ZMod M))=2:=card_pair hba
   have hint:#((r.1∪r.2)∩{b,a})=eT b a r:=by
    unfold eT;by_cases hj:b∈r.1 <;> by_cases hk:a∈r.2
    · simp only[hj,hk,itt]
      rw[show (r.1∪r.2)∩{b,a}={b,a} by ext x;simp only[mem_inter,mu,mn,ms];constructor;exact (·.2);rintro (rfl | rfl);exact ⟨oL hj,oL rfl⟩;exact ⟨oR hk,oR rfl⟩,k]
    · simp only[hj,hk,itt,itf]
      rw[show (r.1∪r.2)∩{b,a}={b} by ext x;simp only[mem_inter,mu,mn,ms];constructor;rintro ⟨h1,rfl | rfl⟩;rfl;simp[ha_nP,hk] at h1;rintro rfl;exact ⟨oL hj,oL rfl⟩,card_singleton]
    · simp only[hj,hk,itt,itf]
      rw[show (r.1∪r.2)∩{b,a}={a} by ext x;simp only[mem_inter,mu,mn,ms];constructor;rintro ⟨h1,rfl | rfl⟩;simp[hj,hb_nQ] at h1;rfl;rintro rfl;exact ⟨oR hk,oR rfl⟩,card_singleton]
    · simp only[hj,hk,itf]
      rw[show (r.1∪r.2)∩{b,a}=∅ by ext x;simp only[mem_inter,mu,mn,ms,notMem_empty,iff_false];rintro ⟨h1,rfl | rfl⟩;simp[hj,hb_nQ] at h1;simp[ha_nP,hk] at h1,card_empty]
   omega
  exact ⟨d,e,hdis,by linear_combination hsum,hlen,cp.mpr hne,f,g⟩
 have l:z3 (fE A b a):=fun r1 h1 r2 h2 hne=>by
  have m:∀ x y:SRow (ZMod M),x∈fE A b a→ y∈fE A b a→ x≠ y→(x.1∩y.2).Nonempty:=by
   intro x y hx hy hi;by_contra he;rw[nne2] at he;have hd:Disjoint x.1 y.2:=disjoint_iff_inter_eq_empty.mpr he;have bx:=c x hx;have by_:=c y hy;have n:=z1 hA (union_subset bx.1 by_.2.1)
    (fun z=>(if z∈x.2 then 1 else 0)+(if z∈y.1 then 1 else 0))
    (by rw[sad,vW bx.2.1,vW by_.1,cud hd]
        have o:=bx.2.2.2.2.1;have p:=by_.2.2.2.2.1;omega)
    (by have: ∑ z∈A,(((if z∈x.2 then 1 else 0)+(if z∈y.1 then 1 else 0):ℕ):ZMod M)*z=
         (∑ z∈A,((if z∈x.2 then 1 else 0:ℕ):ZMod M)*z)+(∑ z∈A,((if z∈y.1 then 1 else 0:ℕ):ZMod M)*z):=by
         rw[← sad];exact sum_congr rfl fun z _ => by push_cast;ring
        rw[this,vU bx.2.1,vU by_.1,sum_union hd]
        linear_combination -bx.2.2.2.1+by_.2.2.2.1)
   have q:x.1=y.1:=by
    ext z;constructor
    · intro hz;have h:=n z (bx.1 hz);simp[hz,dl.mp bx.2.2.1 hz] at h;exact h
    · intro hz;by_contra hn;have h:=n z (by_.1 hz)
      by_cases p:z∈y.2;exact dl.mp by_.2.2.1 hz p;simp[hn,p,hz] at h
   have s:x.2=y.2:=by
    ext z;constructor
    · intro hz;by_contra hn;have h:=n z (bx.2.1 hz)
      by_cases o:z∈x.1;exact dl.mp bx.2.2.1 o hz;simp[o,hn,hz] at h
    · intro hz;have h:=n z (by_.2.1 hz);simp[hz,disjoint_right.mp by_.2.2.1 hz] at h;exact h
   exact hi (Prod.ext q s)
  exact ⟨m r1 r2 h1 h2 hne,m r2 r1 h2 h1 hne.symm⟩
 have t:#(mE A b a)≤1:=card_le_one.mpr fun r1 h1 r2 h2=>by
  by_contra hne
  have b1:=c r1 (mf.mp h1).1;have b2:=c r2 (mf.mp h2).1;have c11:#r1.1=1:=(mf.mp h1).2;have c12:#r1.2=1:=b1.2.2.2.2.1.symm.trans c11;have c21:#r2.1=1:=(mf.mp h2).2;have c22:#r2.2=1:=b2.2.2.2.2.1.symm.trans c21;rcases ce1.mp c11 with ⟨x1,hx1⟩;rcases ce1.mp c12 with ⟨y1,hy1⟩;rcases ce1.mp c21 with ⟨x2,hx2⟩;rcases ce1.mp c22 with ⟨y2,hy2⟩;have ⟨hcr1,hcr2⟩:=l r1 (mf.mp h1).1 r2 (mf.mp h2).1 hne;rcases hcr1 with ⟨z1,hz1⟩;rcases hcr2 with ⟨z2,hz2⟩;have u:=mem_inter.mp hz1;rw[hx1,hy2,ms,ms] at u;have v:=mem_inter.mp hz2;rw[hx2,hy1,ms,ms] at v;have w:x1=y2:=u.1.symm.trans u.2;have ha:x2=y1:=v.1.symm.trans v.2
  have hs1:x1 - y1=2*(a - b):=by have:=b1.2.2.2.1;rw[hx1,hy1,ssn,ssn] at this;exact this
  have hf:x2 - y2=2*(a - b):=by have:=b2.2.2.2.1;rw[hx2,hy2,ssn,ssn] at this;exact this
  have hg:x1∈A:=b1.1 (by rw[hx1];simp)
  have hh:y1∈A:=b1.2.1 (by rw[hy1];simp)
  have hi:=hinj hg hh (by rw[← w,ha] at hf;linear_combination hs1 - hf)
  have o:x1∈r1.1:=by rw[hx1];simp
  have p:x1∈r1.2:=by rw[hy1,← hi];simp
  exact dl.mp b1.2.2.1 o p
 exact ⟨c,l,t⟩
lemma vm {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 {r:SRow (ZMod M)} (hr:r∈fE A b a) :
 (a∈r.2∨oA A b a⊆r.2)∧(b∈r.1∨oA A a b⊆r.1):=by
 have ⟨hpr,hdis,_,hlen,hsum⟩:=mf.mp hr;have d:=mpw.mp (mem_product.mp hpr).1;have e:=mpw.mp (mem_product.mp hpr).2;have f:∀ b a:ZMod M,b∈A→ a∈A→ b≠ a→∀ P Q:Finset (ZMod M),
  P⊆A→ Q⊆A→ Disjoint P Q→#P=#Q→2*b+ ∑ x∈P,x=2*a+ ∑ x∈Q,x→
  a∈Q∨oA A b a⊆Q:=by
  intro b a hbA haA hba P Q hPA hQA hdis hlen hsum;by_cases l:a∈Q;· exact oL l
  · right;intro u hu;by_contra hnu;have ⟨huA,_,hua,c,hcA,_,_,_,h2bc⟩:=mf.mp hu
    let m:ZMod M→ℕ:=fun z=>(if z∈P then 1 else 0)+(if z=c then 2 else 0)
    have g: ∑ z∈A,m z=#(insert a (insert u Q)):=by
     rw[sad,vW hPA,show ∑ z∈A,(if z=c then 2 else 0)=2 by simp[hcA],
      cin (by simp[hua.symm,l]),cin hnu];omega
    have h: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈insert a (insert u Q),z:=by
     have j: ∑ z∈A,(m z:ZMod M)*z=
      (∑ z∈A,((if z∈P then 1 else 0:ℕ):ZMod M)*z)+ ∑ z∈A,if z=c then (2:ZMod M)*z else 0:=by
      rw[← sad];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
     rw[j,vU hPA,show ∑ z∈A,(if z=c then (2:ZMod M)*z else 0)=2*c by simp[hcA],
      sum_insert (by simp[hua.symm,l]),sum_insert hnu]
     linear_combination hsum - h2bc
    have k:=z1 hA (is2 haA (is2 huA hQA)) m g h c hcA;dsimp[m] at k;simp only[itt] at k;split_ifs at k <;> omega
 exact ⟨f b a hbA haA hba r.1 r.2 d e hdis hlen hsum,
  f a b haA hbA hba.symm r.2 r.1 e d hdis.symm hlen.symm hsum.symm⟩
lemma helpers_card_le_five {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (hM:M<2^#A)
 (hno4:∀ c:ZMod M,∀ x∈dom A c,¬(2*x - c∈dom A c∧4*x - 3*c∈dom A c∧8*x - 7*c∈A∧4*x - 3*c≠ x∧8*x - 7*c≠ x))
 (hd6:∀ c:ZMod M,#(dom A c)≤6) {b a:ZMod M} (hbA:b∈A) (haA:a∈A):#(oA A b a)≤5:=by
 let c0:=2*b - a
 have hD6:#(dom A c0)≤6:=hd6 c0
 have d:b∈dom A c0:=mf.mpr ⟨hbA,by convert haA using 1;dsimp[c0];ring⟩
 have e:oA A b a⊆(outSet A c0).erase a:=fun u hu=>by
  have ⟨huA,_,hua,c,hcA,_,_,_,h2bc⟩:=mf.mp hu;refine me.mpr ⟨hua,mi.mpr ⟨c,mf.mpr ⟨hcA,?_⟩,?_⟩⟩
  · convert huA using 1;dsimp[c0];linear_combination -h2bc
  · dsimp[c0];linear_combination -h2bc
 have f:a∈outSet A c0:=mi.mpr ⟨b,d,by dsimp[c0];ring⟩
 have hc:=clc e;rw[cem f,zb hinj c0] at hc;omega
lemma vT {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 (h1:(oA A b a).Nonempty) (h2:(oA A a b).Nonempty) :
 #(oA A b a)=1∧#(oA A a b)=1∧oA A b a=oA A a b∧
 ∀ r∈fE A b a,a∈r.2∨b∈r.1:=by
 have d:∀ u∈oA A b a,∀ v∈oA A a b,u=v:=fun u hu v hv=>by
  have ⟨huA,hub,hua,c,hcA,_,_,_,h1' ⟩:=mf.mp hu;have ⟨hvA,hva,hvb,c',hc'A,_,_,_,h2' ⟩:=mf.mp hv
  by_contra huv
  have e:({a,b,u,v}:Finset (ZMod M))⊆A:=fun z hz=>by simp at hz;rcases hz with rfl | rfl | rfl | rfl <;> assumption
  let m:ZMod M→ℕ:=fun z=>(if z=c then 2 else 0)+(if z=c' then 2 else 0)
  have f: ∑ z∈A,m z=#({a,b,u,v}:Finset (ZMod M)):=by
   rw[sad,show ∑ z∈A,(if z=c then 2 else 0)=2 by simp[hcA],
    show ∑ z∈A,(if z=c' then 2 else 0)=2 by simp[hc'A],
    cin (by simp[hba.symm,hua.symm,hva.symm]),
    cin (by simp[hub.symm,hvb.symm]),card_pair huv]
  have g: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈({a,b,u,v}:Finset (ZMod M)),z:=by
   have h: ∑ z∈A,(m z:ZMod M)*z=(∑ z∈A,if z=c then (2:ZMod M)*z else 0)+ ∑ z∈A,if z=c' then (2:ZMod M)*z else 0:=by
    rw[← sad];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
   rw[h,show ∑ z∈A,(if z=c then (2:ZMod M)*z else 0)=2*c by simp[hcA],
    show ∑ z∈A,(if z=c' then (2:ZMod M)*z else 0)=2*c' by simp[hc'A],
    sum_insert (by simp[hba.symm,hua.symm,hva.symm]),
    sum_insert (by simp[hub.symm,hvb.symm]),sum_pair huv]
   linear_combination -h1' - h2'
  have j:=z1 hA e m f g c hcA;dsimp[m] at j;simp only[itt] at j;split_ifs at j <;> omega
 rcases h1 with ⟨u0,hu0⟩;rcases h2 with ⟨v0,hv0⟩;have k:=d u0 hu0 v0 hv0;subst k;have l:oA A b a={u0}:=ext fun x=>⟨fun hx=>ms.mpr (d x hx u0 hv0),fun hx=>ms.mp hx ▸ hu0⟩;have n:oA A a b={u0}:=ext fun x=>⟨fun hx=>ms.mpr (d u0 hu0 x hx).symm,fun hx=>ms.mp hx ▸ hv0⟩
 refine ⟨by rw[l,card_singleton],by rw[n,card_singleton],l.trans n.symm,fun r hr=>?_⟩;have ⟨hE1a,hE1b⟩:=vm hA hbA haA hba hr;rcases hE1a with ha | hsub2;· exact oL ha
 rcases hE1b with hb | hsub1;· exact oR hb
 exact absurd (hsub2 hu0) (dl.mp (mf.mp hr).2.1 (hsub1 hv0))
lemma vx {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a) :
 mT A a b=mT A b a:=by
 have c:∀ r:SRow (ZMod M),r∈mE A b a↔r.swap∈mE A a b:=fun r=>by
  constructor
  · intro hr;have ⟨hfe,hc⟩:=mf.mp hr;have ⟨hpr,hdis,hne,hlen,hsum⟩:=mf.mp hfe;have ⟨h1,h2⟩:=mem_product.mp hpr
    have d:r.2.Nonempty:=cp.mp (by rw[← hlen];exact cp.mpr hne)
    exact mf.mpr ⟨mf.mpr ⟨mem_product.mpr ⟨h2,h1⟩,hdis.symm,d,hlen.symm,hsum.symm⟩,by dsimp[Prod.swap];rw[← hlen];exact hc⟩
  · intro hr;have ⟨hfe,hc⟩:=mf.mp hr;have ⟨hpr,hdis,hne,hlen,hsum⟩:=mf.mp hfe;have ⟨h2,h1⟩:=mem_product.mp hpr;dsimp[Prod.swap] at hlen hc hne
    have d:r.1.Nonempty:=cp.mp (by rw[← hlen];exact cp.mpr hne)
    exact mf.mpr ⟨mf.mpr ⟨mem_product.mpr ⟨h1,h2⟩,hdis.symm,d,hlen.symm,hsum.symm⟩,by rw[← hlen];exact hc⟩
 unfold mT;by_cases h1:(mE A b a).Nonempty
 · have h2:(mE A a b).Nonempty:=⟨(Classical.choose h1).swap,(c _).mp (ccs h1)⟩
   rw[dif_pos h2,dif_pos h1];have e:=(v7 hA hinj haA hbA hba.symm).2.2;have f:Classical.choose h2=(Classical.choose h1).swap:=
    card_le_one.mp e _ (ccs h2) _ ((c _).mp (ccs h1))
   rw[f];congr 1;unfold eT;dsimp[Prod.swap];omega
 · have h2:¬ (mE A a b).Nonempty:=fun ⟨r,hr⟩=>h1 ⟨r.swap,(c r.swap).mpr (by simpa using hr)⟩
   rw[dif_neg h2,dif_neg h1]
lemma vz {M:ℕ} {A:Finset (ZMod M)} (b a:ZMod M):pJ A a b=pJ A b a:=by
 by_cases h1:(oA A b a).Nonempty <;> by_cases h2:(oA A a b).Nonempty <;> simp[pJ,h1,h2,add_comm]
lemma pair_class_mem {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (hM:M<2^#A)
 (hno4:∀ c:ZMod M,∀ x∈dom A c,¬(2*x - c∈dom A c∧4*x - 3*c∈dom A c∧8*x - 7*c∈A∧4*x - 3*c≠ x∧8*x - 7*c≠ x))
 (hd6:∀ c:ZMod M,#(dom A c)≤6) {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a) :
 (mT A b a,pJ A b a)∈
  ([(-1,-2),(-1,0),(-1,1),(-1,2),(-1,3),(-1,4),(-1,5),
   (0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,-2),(2,0)]:List (ℤ×ℤ)):=by
 have h5_1:=helpers_card_le_five hA hinj hM hno4 hd6 hbA haA;have h5_2:=helpers_card_le_five hA hinj hM hno4 hd6 haA hbA
 have d:∀ (j:ℤ),j=pJ A b a→(j=-2∨(0≤ j∧j≤5)):=fun j hj=>by
  unfold pJ at hj;by_cases hb:(oA A b a).Nonempty∧(oA A a b).Nonempty
  · left;simp[hb] at hj;exact hj
  · right;simp[hb] at hj
    by_cases h1:(oA A b a).Nonempty
    · have h2:oA A a b=∅:=nne2.mp fun h2=>hb ⟨h1,h2⟩;rw[h2,card_empty] at hj;omega
    · have e:oA A b a=∅:=nne2.mp h1;rw[e,card_empty] at hj;omega
 unfold mT;by_cases hm:(mE A b a).Nonempty
 · rw[dif_pos hm]
   set r0:=Classical.choose hm
   have f:r0∈mE A b a:=ccs hm;have g:r0∈fE A b a:=(mf.mp f).1;have k:#r0.1=1:=(mf.mp f).2;have l:=(v7 hA hinj hbA haA hba).1 r0 g;have m:#r0.2=1:=l.2.2.2.2.1.symm.trans k;rcases ce1.mp k with ⟨u,hu⟩;rcases ce1.mp m with ⟨v,hv⟩
   have n:u≠ v:=fun h=>by
    have h1:u∈r0.1:=by rw[hu];simp
    have h2:u∈r0.2:=by rw[hv,h];simp
    exact dl.mp l.2.2.1 h1 h2
   have o:u∈A:=l.1 (by rw[hu];simp)
   have p:v∈A:=l.2.1 (by rw[hv];simp)
   have ⟨hb_nQ,ha_nP⟩:=vg hA hbA haA hba g
   have q:2*b+u=2*a+v:=by
    have:=l.2.2.2.1;rw[hu,hv,ssn,ssn] at this;linear_combination this
   have r:eT b a r0=(if u=b then 1 else 0)+(if v=a then 1 else 0):=by
    unfold eT;simp[hu,hv,eq_comm]
   by_cases hub:u=b <;> by_cases hva:v=a
   ·
    rw[r,if_pos hub,if_pos hva]
    have h3:3*b=3*a:=by rw[hub,hva] at q;linear_combination q
    have s:oA A b a=oA A a b:=by
     have t:∀ x y:ZMod M,3*x=3*y→ oA A x y⊆oA A y x:=fun x y h3xy w hw=>by
      have ⟨hwA,hwx,hwy,c,hcA,hcx,hcy,hcw,heq⟩:=mf.mp hw
      exact mf.mpr ⟨hwA,hwy,hwx,c,hcA,hcy,hcx,hcw,by linear_combination heq - h3xy⟩
     exact Finset.Subset.antisymm (t b a h3) (t a b h3.symm)
    unfold pJ;by_cases hne:(oA A b a).Nonempty
    · simp[hne,← s]
    · have he:oA A b a=∅:=nne2.mp hne;simp[he,← s]
   ·
    rw[r,if_pos hub,if_neg hva];have z:=vm hA hbA haA hba g;have ha:v≠ b:=fun h=>n (hub.trans h.symm)
    have hd:3*b=2*a+v:=by rw[hub] at q;linear_combination q
    have hf:a∉r0.2:=by rw[hv,ms];exact Ne.symm hva
    have hg:oA A b a⊆{v}:=by
     rcases z.1 with ha_in | t
     · exact absurd ha_in hf
     · rw[hv] at t;exact t
    have hHab_le4:#(oA A a b)≤4:=by
     let c0:=2*a - b
     have hD6:#(dom A c0)≤6:=hd6 c0
     have hi:a∈dom A c0:=mf.mpr ⟨haA,by convert hbA using 1;dsimp[c0];ring⟩
     have hk:b∈dom A c0:=mf.mpr ⟨hbA,by convert p using 1;dsimp[c0];linear_combination hd⟩
     have hl:oA A a b⊆((outSet A c0).erase b).erase v:=fun w hw=>by
      have ⟨hwA,_,hwb,c,hcA,hca,hcb,hcw,heq⟩:=mf.mp hw
      have hn:w≠ v:=fun h=>hcb (hinj hcA hbA (by rw[h] at heq;linear_combination -heq - hd))
      exact me.mpr ⟨hn,me.mpr ⟨hwb,mi.mpr ⟨c,mf.mpr ⟨hcA,by convert hwA using 1;dsimp[c0];linear_combination -heq⟩,by dsimp[c0];linear_combination -heq⟩⟩⟩
     have hbO:b∈outSet A c0:=mi.mpr ⟨a,hi,by dsimp[c0];ring⟩
     have hvO:v∈(outSet A c0).erase b:=me.mpr ⟨ha,mi.mpr ⟨b,hk,by dsimp[c0];linear_combination hd⟩⟩
     have hc:=clc hl;rw[cem hvO,cem hbO,zb hinj c0] at hc;omega
    have hq:¬ ((oA A b a).Nonempty∧(oA A a b).Nonempty):=by
     rintro ⟨hn1,hn2⟩
     have ⟨_,_,hheq,_⟩:=vT hA hbA haA hba hn1 hn2;rcases hn1 with ⟨w,hw⟩;have hn:w=v:=ms.mp (hg hw)
     have ⟨_,_,_,c,hcA,_,hcb,_,heq⟩:=mf.mp (show w∈oA A a b by rw[← hheq];exact hw)
     exact hcb (hinj hcA hbA (by rw[hn] at heq;linear_combination -heq - hd))
    have hr:pJ A b a≤4:=by
     unfold pJ;rw[if_neg hq];by_cases hn1:(oA A b a).Nonempty
     · have hs:oA A a b=∅:=nne2.mp fun h=>hq ⟨hn1,h⟩;rw[hs,card_empty]
       have:=clc hg;rw[card_singleton] at this;omega
     · have ht:oA A b a=∅:=nne2.mp hn1;rw[ht,card_empty];omega
    have hx:0≤ pJ A b a:=by unfold pJ;rw[if_neg hq];omega
    change (1,pJ A b a)∈_
    have hy:pJ A b a=0∨pJ A b a=1∨pJ A b a=2∨pJ A b a=3∨pJ A b a=4:=by omega
    rcases hy with h | h | h | h | h <;> simp[h]
   ·
    rw[r,if_neg hub,if_pos hva];have z:=vm hA hbA haA hba g;have hz:u≠ a:=fun h=>n (h.trans hva.symm)
    have h3a:3*a=2*b+u:=by rw[hva] at q;linear_combination -q
    have hab:b∉r0.1:=by rw[hu,ms];exact Ne.symm hub
    have hac:oA A a b⊆{u}:=by
     rcases z.2 with hb_in | t
     · exact absurd hb_in hab
     · rw[hu] at t;exact t
    have hHba_le4:#(oA A b a)≤4:=by
     let c0:=2*b - a
     have hD6:#(dom A c0)≤6:=hd6 c0
     have hk:b∈dom A c0:=mf.mpr ⟨hbA,by convert haA using 1;dsimp[c0];ring⟩
     have hi:a∈dom A c0:=mf.mpr ⟨haA,by convert o using 1;dsimp[c0];linear_combination h3a⟩
     have hl:oA A b a⊆((outSet A c0).erase a).erase u:=fun w hw=>by
      have ⟨hwA,_,hwa,c,hcA,hcb,hca,hcw,heq⟩:=mf.mp hw
      have hwu:w≠ u:=fun h=>hca (hinj hcA haA (by rw[h] at heq;linear_combination -heq - h3a))
      exact me.mpr ⟨hwu,me.mpr ⟨hwa,mi.mpr ⟨c,mf.mpr ⟨hcA,by convert hwA using 1;dsimp[c0];linear_combination -heq⟩,by dsimp[c0];linear_combination -heq⟩⟩⟩
     have haO:a∈outSet A c0:=mi.mpr ⟨b,hk,by dsimp[c0];ring⟩
     have huO:u∈(outSet A c0).erase a:=me.mpr ⟨hz,mi.mpr ⟨a,hi,by dsimp[c0];linear_combination h3a⟩⟩
     have hc:=clc hl;rw[cem huO,cem haO,zb hinj c0] at hc;omega
    have hq:¬ ((oA A b a).Nonempty∧(oA A a b).Nonempty):=by
     rintro ⟨hn1,hn2⟩
     have ⟨_,_,hheq,_⟩:=vT hA hbA haA hba hn1 hn2;rcases hn2 with ⟨w,hw⟩;have hwu:w=u:=ms.mp (hac hw)
     have ⟨_,_,_,c,hcA,_,hca,_,heq⟩:=mf.mp (show w∈oA A b a by rw[hheq];exact hw)
     exact hca (hinj hcA haA (by rw[hwu] at heq;linear_combination -heq - h3a))
    have hr:pJ A b a≤4:=by
     unfold pJ;rw[if_neg hq];by_cases hn2:(oA A a b).Nonempty
     · have ht:oA A b a=∅:=nne2.mp fun h=>hq ⟨h,hn2⟩;rw[ht,card_empty]
       have:=clc hac;rw[card_singleton] at this;omega
     · have hs:oA A a b=∅:=nne2.mp hn2;rw[hs,card_empty];omega
    have hx:0≤ pJ A b a:=by unfold pJ;rw[if_neg hq];omega
    change (1,pJ A b a)∈_
    have hy:pJ A b a=0∨pJ A b a=1∨pJ A b a=2∨pJ A b a=3∨pJ A b a=4:=by omega
    rcases hy with h | h | h | h | h <;> simp[h]
   ·
    rw[r,if_neg hub,if_neg hva];have z:=vm hA hbA haA hba g
    have hg:oA A b a⊆{v}:=by
     rcases z.1 with ha_in | t
     · exfalso;exact hva (by rw[hv,ms] at ha_in;exact ha_in.symm)
     · rw[hv] at t;exact t
    have hac:oA A a b⊆{u}:=by
     rcases z.2 with hb_in | t
     · exfalso;exact hub (by rw[hu,ms] at hb_in;exact hb_in.symm)
     · rw[hu] at t;exact t
    have hq:¬ ((oA A b a).Nonempty∧(oA A a b).Nonempty):=by
     rintro ⟨hn1,hn2⟩
     have ⟨_,_,hheq,_⟩:=vT hA hbA haA hba hn1 hn2;rcases hn1 with ⟨w,hw⟩;exact n ((ms.mp (hac (hheq ▸ hw))).symm.trans (ms.mp (hg hw)))
    have hj_le1:pJ A b a≤1:=by
     unfold pJ;rw[if_neg hq];by_cases hn1:(oA A b a).Nonempty
     · have hs:oA A a b=∅:=nne2.mp fun h=>hq ⟨hn1,h⟩;rw[hs,card_empty]
       have:=clc hg;rw[card_singleton] at this;omega
     · have ht:oA A b a=∅:=nne2.mp hn1;rw[ht,card_empty]
       have:=clc hac;rw[card_singleton] at this;omega
    have hx:0≤ pJ A b a:=by unfold pJ;rw[if_neg hq];omega
    change (0,pJ A b a)∈_
    have hy:pJ A b a=0∨pJ A b a=1:=by omega
    rcases hy with h | h <;> simp[h]
 · rw[dif_neg hm]
   have hj:=d (pJ A b a) rfl;rcases hj with h | ⟨h0,h5⟩
   · simp[h]
   · have hy:pJ A b a=0∨pJ A b a=1∨pJ A b a=2∨pJ A b a=3∨pJ A b a=4∨pJ A b a=5:=by omega
     rcases hy with h | h | h | h | h | h <;> simp[h]
def sM {M:ℕ} (c x:ZMod M):ZMod M:=2*x - c
def nD {M:ℕ} (A:Finset (ZMod M)):Prop:=
 ∀ c:ZMod M,∀ x∈dom A c,
  ¬(2*x - c∈dom A c∧4*x - 3*c∈dom A c∧8*x - 7*c∈A∧
   4*x - 3*c≠ x∧8*x - 7*c≠ x)
def wh {M:ℕ} (A:Finset (ZMod M)) (c b:ZMod M):Prop:=
 b∈dom A c∧sM c b∈dom A c∧sM c (sM c b)∈dom A c∧
  sM c (sM c (sM c b))=b
noncomputable def oP {M:ℕ} (A:Finset (ZMod M)) (m j:ℤ):Finset (ZMod M×ZMod M):=
 A.offDiag.filter fun p=>mT A p.1 p.2=m∧pJ A p.1 p.2=j∧(oA A p.1 p.2).Nonempty
noncomputable def tS {M:ℕ} [NeZero M] (A:Finset (ZMod M)):ℕ:=
 ((univ:Finset (ZMod M)).filter fun c=>#(dom A c)=5).sum fun c=>
  #((dom A c).filter fun b=>wh A c b)
lemma dC {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {c:ZMod M} (h2:2≤#(dom A c)) :
 c∉A:=by
 intro b
 have hcD:c∈dom A c:=mf.mpr ⟨b,by simpa[two_mul] using b⟩
 rcases exists_mem_ne (by omega:1<#(dom A c)) c with ⟨x,hxD,hxc⟩;have ⟨hxA,hx2⟩:=mf.mp hxD
 have a:x+x=c+(2*x - c):=by ring
 rcases z2 hA hinj hxA hxA b hx2 a with ⟨h1,_⟩ | ⟨h1,_⟩
 · exact hxc h1
 · exact hxc (by linear_combination -h1:x=c)
lemma wk {M:ℕ} [NeZero M] :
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
 · refine ⟨0,fun d hd=>oL ?_⟩
   have a:M∣3*d.val:=(ZMod.natCast_eq_zero_iff (3*d.val) M).mp (by
    push_cast;rw[ZMod.natCast_zmod_val];exact hd)
   have e:Nat.Coprime M 3:=(Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm;have f:M∣d.val:=e.dvd_of_dvd_mul_left a;have b:=ZMod.val_lt d;rw[← ZMod.natCast_zmod_val d,Nat.eq_zero_of_dvd_of_lt f b];simp
lemma wl {M:ℕ} [NeZero M] :
 ∃ k:ZMod M,∀ d:ZMod M,6*d=0→2*d≠0→3*d≠0→ d=k∨d=-k:=by
 have hMpos:0< M:=Nat.pos_of_ne_zero (NeZero.ne M);by_cases h6:6∣M
 · rcases h6 with ⟨q,hMq⟩;refine ⟨(q:ZMod M),fun d hd h2 h3=>?_⟩
   have a:M∣6*d.val:=(ZMod.natCast_eq_zero_iff (6*d.val) M).mp (by
    push_cast;rw[ZMod.natCast_zmod_val];exact hd)
   have hlt:=ZMod.val_lt d;rcases a with ⟨t,ht⟩
   have ht_lt:t<6:=by nlinarith
   have hc:t=0∨t=1∨t=2∨t=3∨t=4∨t=5:=by omega
   rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
   · exfalso;apply h2;rw[← ZMod.natCast_zmod_val d,show d.val=0 by omega];simp
   · left;rw[← ZMod.natCast_zmod_val d,show d.val=q by nlinarith]
   · exfalso;apply h3;rw[← ZMod.natCast_zmod_val d,show d.val=2*q by nlinarith]
     have hz:((6*q:ℕ):ZMod M)=0:=by rw[← hMq];simp
     push_cast at hz ⊢;linear_combination hz
   · exfalso;apply h2;rw[← ZMod.natCast_zmod_val d,show d.val=3*q by nlinarith]
     have hz:((6*q:ℕ):ZMod M)=0:=by rw[← hMq];simp
     push_cast at hz ⊢;linear_combination hz
   · exfalso;apply h3;rw[← ZMod.natCast_zmod_val d,show d.val=4*q by nlinarith]
     have hz:((6*q:ℕ):ZMod M)=0:=by rw[← hMq];simp
     push_cast at hz ⊢;linear_combination 2*hz
   · right;rw[← ZMod.natCast_zmod_val d,show d.val=5*q by nlinarith]
     have hz:((6*q:ℕ):ZMod M)=0:=by rw[← hMq];simp
     push_cast at hz ⊢;linear_combination hz
 · refine ⟨0,fun d hd h2 h3=>?_⟩;exfalso
   have a:M∣6*d.val:=(ZMod.natCast_eq_zero_iff (6*d.val) M).mp (by
    push_cast;rw[ZMod.natCast_zmod_val];exact hd)
   by_cases f:2∣M
   · rcases f with ⟨m,hMm⟩
     have b:¬ (3∣m):=fun ⟨q,hq⟩=>h6 ⟨q,by omega⟩
     have c:m∣3*d.val:=by rcases a with ⟨t,ht⟩;exact ⟨t,by nlinarith⟩
     have e:m∣d.val:=((Nat.prime_three.coprime_iff_not_dvd.mpr b).symm).dvd_of_dvd_mul_left c;apply h2;rw[← ZMod.natCast_zmod_val d];rcases e with ⟨t,ht⟩;rw[ht]
     have hz:((2*m:ℕ):ZMod M)=0:=by rw[← hMm];simp
     push_cast at hz ⊢;linear_combination (t:ZMod M)*hz
   · have c:M∣3*d.val:=((Nat.prime_two.coprime_iff_not_dvd.mpr f).symm).dvd_of_dvd_mul_left (by rwa [show 6*d.val=2*(3*d.val) by ring] at a)
     apply h3;rw[← ZMod.natCast_zmod_val d]
     have:((3*d.val:ℕ):ZMod M)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr c
     push_cast at this;exact this
lemma w0 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (d:ZMod M) :
 #(A.offDiag.filter fun p=>p.1 - p.2=d)≤1:=by
 refine card_le_one.mpr fun p1 h1 p2 h2=>?_;have ⟨hp1,hd1⟩:=mf.mp h1;have ⟨hp2,hd2⟩:=mf.mp h2;have ⟨hb1,ha1,hne1⟩:=mo.mp hp1;have ⟨hb2,ha2,_⟩:=mo.mp hp2
 rcases z2 hA hinj hb1 ha2 hb2 ha1 (by linear_combination hd1 - hd2) with ⟨hb,ha⟩ | ⟨he,_⟩
 · exact Prod.ext hb ha.symm
 · exact absurd he hne1
lemma wj {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) :
 #(A.offDiag.filter fun p=>mT A p.1 p.2=2)≤2:=by
 rcases wk (M:=M) with ⟨k,hk⟩;have c:(A.offDiag.filter fun p=>mT A p.1 p.2=2)⊆
  (A.offDiag.filter fun p=>p.1 - p.2=k)∪(A.offDiag.filter fun p=>p.1 - p.2=-k):=by
  intro ⟨b,a⟩ hp;have ⟨hmem,hm2⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hmem;unfold mT at hm2;by_cases h:(mE A b a).Nonempty
  · rw[dif_pos h] at hm2
    have d:eT b a (Classical.choose h)=2:=by
     have:((eT b a (Classical.choose h):ℕ):ℤ)=2:=hm2;exact_mod_cast this
    have e:=ccs h;have ⟨hfe,hc1⟩:=mf.mp e;have ⟨_,_,_,_,hsum⟩:=mf.mp hfe
    have f:b∈(Classical.choose h).1∧a∈(Classical.choose h).2:=by
     unfold eT at d;split_ifs at d <;> first | omega | exact ⟨‹_›,‹_›⟩
    have g:#(Classical.choose h).2=1:=
     (v7 hA hinj hbA haA hba).1 _ hfe |>.2.2.2.2.1.symm.trans hc1
    have h1:(Classical.choose h).1={b}:=eq_singleton_iff_unique_mem.mpr
     ⟨f.1,fun x hx=>card_le_one.mp (le_of_eq hc1) _ hx _ f.1⟩
    have h2:(Classical.choose h).2={a}:=eq_singleton_iff_unique_mem.mpr
     ⟨f.2,fun x hx=>card_le_one.mp (le_of_eq g) _ hx _ f.2⟩
    rw[h1,h2,ssn,ssn] at hsum
    have h3:3*(b - a)=0:=by linear_combination hsum
    rcases hk (b - a) h3 with h0 | hpos | hneg
    · exact absurd (sub_eq_zero.mp h0) hba
    · exact mem_union_left _ (mf.mpr ⟨hmem,hpos⟩)
    · exact mem_union_right _ (mf.mpr ⟨hmem,hneg⟩)
  · rw[dif_neg h] at hm2;omega
 calc #(A.offDiag.filter fun p=>mT A p.1 p.2=2)
     ≤#((A.offDiag.filter fun p=>p.1 - p.2=k)∪(A.offDiag.filter fun p=>p.1 - p.2=-k)):=clc c
   _≤#(A.offDiag.filter fun p=>p.1 - p.2=k)+#(A.offDiag.filter fun p=>p.1 - p.2=-k):=card_union_le _ _
   _≤1+1:=Nat.add_le_add (w0 hA hinj k) (w0 hA hinj (-k))
lemma wx {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) :
 ∑ p∈A.offDiag,(pJ A p.1 p.2).natAbs=
  2*#(A.offDiag.filter fun p=>mT A p.1 p.2=0):=by
 have d:∀ p∈A.offDiag,(pJ A p.1 p.2).natAbs=#(oA A p.1 p.2)+#(oA A p.2 p.1):=by
  intro ⟨b,a⟩ hp;have ⟨hbA,haA,hba⟩:=mo.mp hp;unfold pJ;by_cases hb:(oA A b a).Nonempty∧(oA A a b).Nonempty
  · rw[if_pos hb];have ⟨h1,h2,_,_⟩:=vT hA hbA haA hba hb.1 hb.2;rw[h1,h2];rfl
  · rw[if_neg hb];exact Int.natAbs_natCast _
 have e: ∑ p∈A.offDiag,#(oA A p.2 p.1)= ∑ p∈A.offDiag,#(oA A p.1 p.2):=
  sum_bij (fun p _ => p.swap)
   (fun p hp=>let ⟨h1,h2,h3⟩:=mo.mp hp;mo.mpr ⟨h2,h1,h3.symm⟩)
   (fun _ _ _ _ h=>Prod.swap_injective h)
   (fun p hp=>⟨p.swap,let ⟨h1,h2,h3⟩:=mo.mp hp;mo.mpr ⟨h2,h1,h3.symm⟩,Prod.swap_swap p⟩)
   (fun _ _ => rfl)
 have f:∀ p∈A.offDiag,mT A p.1 p.2=0↔zd A p.1 p.2:=by
  intro ⟨b,a⟩ hp;have ⟨hbA,haA,hba⟩:=mo.mp hp;unfold mT zd
  constructor
  · intro hm
    by_cases t:(mE A b a).Nonempty
    · rw[dif_pos t] at hm
      have g:eT b a (Classical.choose t)=0:=by
       have:((eT b a (Classical.choose t):ℕ):ℤ)=0:=hm;exact_mod_cast this
      have ⟨hfe,hc1⟩:=mf.mp (ccs t);have j:=(v7 hA hinj hbA haA hba).1 _ hfe;have k:#(Classical.choose t).2=1:=j.2.2.2.2.1.symm.trans hc1;have ⟨hb_nQ,ha_nP⟩:=vg hA hbA haA hba hfe
      have l:b∉(Classical.choose t).1∧a∉(Classical.choose t).2:=by
       unfold eT at g;constructor <;> intro h <;> simp[h] at g
      rcases ce1.mp hc1 with ⟨u,hu⟩;rcases ce1.mp k with ⟨v,hv⟩
      have m:2*b+u=2*a+v:=by
       have:=j.2.2.2.1;rw[hu,hv,ssn,ssn] at this;linear_combination this
      have n:u≠ b:=fun h=>l.1 (by rw[hu,h];simp)
      have o:u≠ a:=fun h=>ha_nP (by rw[hu,h];simp)
      have q:v≠ b:=fun h=>hb_nQ (by rw[hv,h];simp)
      have r:v≠ a:=fun h=>l.2 (by rw[hv,h];simp)
      have s:u≠ v:=fun h=>by
       have h1:u∈(Classical.choose t).1:=by rw[hu];exact ms2 u
       have h2:u∈(Classical.choose t).2:=by rw[hv,← h];exact ms2 u
       exact dl.mp j.2.2.1 h1 h2
      exact ⟨u,me.mpr ⟨o,me.mpr ⟨n,j.1 (by rw[hu];simp)⟩⟩,
       v,me.mpr ⟨r,me.mpr ⟨q,j.2.1 (by rw[hv];simp)⟩⟩,s,m⟩
    · rw[dif_neg t] at hm;omega
  · rintro ⟨u,huE,v,hvE,s,m⟩
    have ⟨o,n,huA⟩:u≠ a∧u≠ b∧u∈A:=by simpa[me] using huE
    have ⟨r,q,hvA⟩:v≠ a∧v≠ b∧v∈A:=by simpa[me] using hvE
    have hr:({u},{v})∈mE A b a:=mf.mpr
     ⟨mf.mpr ⟨mem_product.mpr ⟨mpw.mpr (singleton_subset_iff.mpr huA),
      mpw.mpr (singleton_subset_iff.mpr hvA)⟩,
      disjoint_singleton.mpr s,singleton_nonempty u,rfl,by simpa using m⟩,card_singleton u⟩
    have t:(mE A b a).Nonempty:=⟨_,hr⟩;rw[dif_pos t];have w:=card_le_one.mp (v7 hA hinj hbA haA hba).2.2 _ (ccs t) _ hr;rw[w];unfold eT;simp[Ne.symm n,Ne.symm r]
 have y: ∑ p∈A.offDiag,#(oA A p.1 p.2)=
  #(A.offDiag.filter fun p=>zd A p.1 p.2):=by
  let LHS:=A.offDiag.sigma fun p=>oA A p.1 p.2
  let RHS:=A.offDiag.filter fun p=>zd A p.1 p.2
  change _ = #RHS;rw[← card_sigma]
  let getC:ZMod M→ ZMod M→ ZMod M→ ZMod M:=fun b a u=>
   if h:∃ c∈A,c≠ b∧c≠ a∧c≠ u∧2*b+u=2*c+a then Classical.choose h else 0
  have z:∀ p∈LHS,getC p.1.1 p.1.2 p.2∈A∧getC p.1.1 p.1.2 p.2≠ p.1.1∧
   getC p.1.1 p.1.2 p.2≠ p.1.2∧getC p.1.1 p.1.2 p.2≠ p.2∧
   2*p.1.1+p.2=2*getC p.1.1 p.1.2 p.2+p.1.2:=fun ⟨⟨b,a⟩,u⟩ hp=>by
   have h:=(mf.mp (msg.mp hp).2).2.2.2;dsimp[getC];rw[dif_pos h];exact ccs h
  refine card_bij (fun p _ => (p.1.1,getC p.1.1 p.1.2 p.2))
   (fun ⟨⟨b,a⟩,u⟩ hp=>by
    have ⟨hbA,haA,hba⟩:=mo.mp (msg.mp hp).1;have ⟨huA,n,o,_⟩:=mf.mp (msg.mp hp).2;have ⟨hcA,hcb,hca,hcu,w⟩:=z ⟨⟨b,a⟩,u⟩ hp;exact mf.mpr ⟨mo.mpr ⟨hbA,hcA,hcb.symm⟩,
     u,me.mpr ⟨hcu.symm,me.mpr ⟨n,huA⟩⟩,
     a,me.mpr ⟨hca.symm,me.mpr ⟨hba.symm,haA⟩⟩,o,w⟩)
   (fun ⟨⟨b1,a1⟩,u1⟩ h1 ⟨⟨b2,a2⟩,u2⟩ h2 w=>by
    have hb:b1=b2:=congrArg Prod.fst w;subst hb;have hce:getC b1 a1 u1=getC b1 a2 u2:=congrArg Prod.snd w;have ⟨hu1A,_,hua1,_⟩:=mf.mp (msg.mp h1).2;have ⟨hu2A,_,_,_⟩:=mf.mp (msg.mp h2).2;have ⟨_,ha1A,_⟩:=mo.mp (msg.mp h1).1;have ⟨_,ha2A,_⟩:=mo.mp (msg.mp h2).1;have g1:=z ⟨⟨b1,a1⟩,u1⟩ h1;have g2:=z ⟨⟨b1,a2⟩,u2⟩ h2
    rcases z2 hA hinj hu1A ha2A hu2A ha1A (by linear_combination g1.2.2.2.2 - g2.2.2.2.2+2*hce) with ⟨hu,ha⟩ | ⟨h1',_⟩
    · exact congrArg₂ (fun a u=>(⟨(b1,a),u⟩:Σ _:ZMod M×ZMod M,ZMod M)) ha.symm hu
    · exact absurd h1' hua1)
   (fun ⟨b,c⟩ hp=>by
    have ⟨hmem,u,huE,a,haE,o,w⟩:=mf.mp hp;have ⟨hbA,hcA,hbc⟩:=mo.mp hmem
    have ⟨huc,n,huA⟩:u≠ c∧u≠ b∧u∈A:=by simpa[me] using huE
    have ⟨hac,hab,haA⟩:a≠ c∧a≠ b∧a∈A:=by simpa[me] using haE
    have hd:(⟨(b,a),u⟩:Σ _:ZMod M×ZMod M,ZMod M)∈LHS:=msg.mpr
     ⟨mo.mpr ⟨hbA,haA,hab.symm⟩,mf.mpr ⟨huA,n,o,c,hcA,hbc.symm,hac.symm,huc.symm,w⟩⟩
    have gc:=z ⟨(b,a),u⟩ hd
    exact ⟨⟨(b,a),u⟩,hd,Prod.ext rfl (hinj gc.1 hcA (by linear_combination -gc.2.2.2.2+w))⟩)
 rw[sum_congr rfl d,sad,e,← two_mul,y];congr 2;ext p;simp only[mf];exact and_congr_right fun hp=>(f p hp).symm
lemma wH {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 {F:Finset (SRow (ZMod M))} (hF:F⊆fE A b a)
 (hcr:z3 F) :
 let f:SRow (ZMod M)→ SRow (ZMod M):=fun r=>(r.1.erase b,r.2.erase a)
 Set.InjOn f (F:Set (SRow (ZMod M)))∧
 (∀ g∈F.image f,g.1⊆(A.erase b).erase a∧g.2⊆(A.erase b).erase a∧Disjoint g.1 g.2)∧
 z3 (F.image f):=by
 intro f;refine ⟨?_,?_,?_⟩
 · intro r1 h1 r2 h2 heq;have c:=hF h1;have d:=hF h2;have ⟨_,_,_,hlen1,hsum1⟩:=mf.mp c;have ⟨_,_,_,hlen2,hsum2⟩:=mf.mp d;have e:r1.1.erase b=r2.1.erase b:=congrArg Prod.fst heq;have j:r1.2.erase a=r2.2.erase a:=congrArg Prod.snd heq
   have k:∀ (S:Finset (ZMod M)) (x:ZMod M),#S=#(S.erase x)+if x∈S then 1 else 0:=fun S x=>by
    by_cases hx:x∈S
    · rw[if_pos hx,cem hx];have:=cp.mpr ⟨x,hx⟩;omega
    · rw[if_neg hx,erase_eq_of_notMem hx,add_zero]
   have l:∀ (S:Finset (ZMod M)) (x:ZMod M),∑ z∈S,z= ∑ z∈S.erase x,z+if x∈S then x else 0:=fun S x=>by
    by_cases hx:x∈S
    · rw[if_pos hx,add_comm];exact (as2 S id hx).symm
    · rw[if_neg hx,erase_eq_of_notMem hx,add_zero]
   have s1:=k r1.1 b;have s2:=k r2.1 b;have t1:=k r1.2 a;have t2:=k r2.2 a;have m:=l r1.1 b;have n:=l r2.1 b;have o:=l r1.2 a;have p:=l r2.2 a;rw[e] at s1 m;rw[j] at t1 o
   have q:(b∈r1.1)↔(b∈r2.1):=by
    by_contra hiff;push Not at hiff
    by_cases hc:b∈r1.1
    · have s:b∉r2.1:=by tauto
      have t:a∈r1.2:=by by_contra h;by_cases h2':a∈r2.2 <;> simp[hc,s,h,h2'] at s1 s2 t1 t2 <;> omega
      have u:a∉r2.2:=by intro h;simp[hc,s,t,h] at s1 s2 t1 t2;omega
      simp[hc,s,t,u] at m n o p
      exact hba (by linear_combination hsum1 - hsum2 - m+n+o - p)
    · have s:b∈r2.1:=by tauto
      have u:a∈r2.2:=by by_contra h;by_cases h1':a∈r1.2 <;> simp[hc,s,h1',h] at s1 s2 t1 t2 <;> omega
      have t:a∉r1.2:=by intro h;simp[hc,s,h,u] at s1 s2 t1 t2;omega
      simp[hc,s,t,u] at m n o p
      exact hba (by linear_combination hsum2 - hsum1 - n+m+p - o)
   have v:(a∈r1.2)↔(a∈r2.2):=by
    by_cases t:a∈r1.2 <;> by_cases u:a∈r2.2 <;> by_cases hc:b∈r1.1 <;> simp[q,t,u] at s1 s2 t1 t2 ⊢ <;> try omega
   refine Prod.ext ?_ ?_
   · by_cases hc:b∈r1.1
     · rw[← insert_erase hc,← insert_erase (q.mp hc),e]
     · rw[← erase_eq_of_notMem hc,← erase_eq_of_notMem (mt q.mpr hc),e]
   · by_cases t:a∈r1.2
     · rw[← insert_erase t,← insert_erase (v.mp t),j]
     · rw[← erase_eq_of_notMem t,← erase_eq_of_notMem (mt v.mpr t),j]
 · intro g hg
   rcases mi.mp hg with ⟨r,hr,rfl⟩;have w:=hF hr;have ⟨hpr,hdis,_,_,_⟩:=mf.mp w;have y:=mpw.mp (mem_product.mp hpr).1;have h2A:=mpw.mp (mem_product.mp hpr).2;have ⟨hb_nQ,ha_nP⟩:=vg hA hbA haA hba w;exact ⟨fun x hx=>me.mpr ⟨fun h=>ha_nP (h ▸ qme hx),me.mpr ⟨(me.mp hx).1,y (qme hx)⟩⟩,
    fun x hx=>me.mpr ⟨(me.mp hx).1,me.mpr ⟨fun h=>hb_nQ (h ▸ qme hx),h2A (qme hx)⟩⟩,
    hdis.mono (es _ _) (es _ _)⟩
 · intro g1 hg1 g2 hg2 hne
   rcases mi.mp hg1 with ⟨r1,h1,rfl⟩;rcases mi.mp hg2 with ⟨r2,h2,rfl⟩;have h12:r1≠ r2:=fun h=>hne (congrArg f h);have ⟨hc1,hc2⟩:=hcr r1 h1 r2 h2 h12;have ⟨hb_nQ1,ha_nP1⟩:=vg hA hbA haA hba (hF h1);have ⟨hb_nQ2,ha_nP2⟩:=vg hA hbA haA hba (hF h2);refine ⟨?_,?_⟩
   · rcases hc1 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;exact ⟨x,mem_inter.mpr ⟨me.mpr ⟨fun h=>hb_nQ2 (h ▸ hx2),hx1⟩,me.mpr ⟨fun h=>ha_nP1 (h ▸ hx1),hx2⟩⟩⟩
   · rcases hc2 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;exact ⟨x,mem_inter.mpr ⟨me.mpr ⟨fun h=>hb_nQ1 (h ▸ hx2),hx1⟩,me.mpr ⟨fun h=>ha_nP2 (h ▸ hx1),hx2⟩⟩⟩
lemma vN {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 (hm0:mT A b a=0) :
 ∃ (u v:ZMod M),u∈A∧v∈A∧u≠ b∧u≠ a∧v≠ b∧v≠ a∧u≠ v∧
  2*b+v=2*a+u∧
  oA A b a⊆{u}∧
  (∀ r∈hX A b a,u∈r.1∧v∈r.2∧u∉r.2∧v∉r.1)∧
  (let f:SRow (ZMod M)→ SRow (ZMod M):=fun r=>(r.1.erase u,r.2.erase v)
   Set.InjOn f (hX A b a:Set (SRow (ZMod M)))∧
   (∀ g∈(hX A b a).image f,g.1⊆(A.erase u).erase v∧g.2⊆(A.erase u).erase v∧Disjoint g.1 g.2)∧
   z3 ((hX A b a).image f)∧
   (∀ g∈(hX A b a).image f,∑ x∈g.1,x - ∑ x∈g.2,x=2*(v - u))∧
   (∀ g∈(hX A b a).image f,#g.1=#g.2∧1≤#g.1)∧
   (∀ r∈hX A b a,#(f r).1=#r.1 - 1∧#(f r).2=#r.2 - 1∧z4 (f r)=4 / (4:ℚ)^#r.1)):=by
 have c:(mE A b a).Nonempty:=by
  by_contra h;unfold mT at hm0;rw[dif_neg h] at hm0;omega
 have d:eT b a (Classical.choose c)=0:=by
  unfold mT at hm0;rw[dif_pos c] at hm0;exact_mod_cast hm0
 set r0:=Classical.choose c
 have e:r0∈mE A b a:=ccs c;have ⟨hr0,hc1⟩:=mf.mp e;have j:=(v7 hA hinj hbA haA hba).1 r0 hr0;have k:#r0.2=1:=j.2.2.2.2.1.symm.trans hc1;rcases ce1.mp hc1 with ⟨v,hv⟩;rcases ce1.mp k with ⟨u,hu⟩
 have l:v∈A:=j.1 (by rw[hv];simp)
 have m:u∈A:=j.2.1 (by rw[hu];simp)
 have ⟨hb_nQ,ha_nP⟩:=vg hA hbA haA hba hr0
 have n:b∉r0.1∧a∉r0.2:=by unfold eT at d;split_ifs at d <;> first | omega | assumption | exact ⟨‹_›,‹_›⟩
 have o:v≠ b:=fun h=>n.1 (by rw[hv,h];simp)
 have p:v≠ a:=fun h=>ha_nP (by rw[hv,h];simp)
 have q:u≠ b:=fun h=>hb_nQ (by rw[hu,h];simp)
 have s:u≠ a:=fun h=>n.2 (by rw[hu,h];simp)
 have t:u≠ v:=fun h=>by
  have h1:v∈r0.1:=by rw[hv];exact ms2 v
  have h2:v∈r0.2:=by rw[hu,h];exact ms2 v
  exact dl.mp j.2.2.1 h1 h2
 have z:2*b+v=2*a+u:=by
  have:=j.2.2.2.1;rw[hv,hu,ssn,ssn] at this;linear_combination this
 have ha:=(v7 hA hinj hbA haA hba).2.1
 have hHu:oA A b a⊆{u}:=fun w hw=>by
  rcases (vm hA hbA haA hba hr0).1 with ha_in | hsub
  · exact absurd ha_in n.2
  · rw[hu] at hsub;exact hsub hw
 have hc:∀ r∈hX A b a,u∈r.1∧v∈r.2∧u∉r.2∧v∉r.1:=fun r hr=>by
  have ⟨hrF,hge2⟩:=mf.mp hr
  have hd:r≠ r0:=fun h=>by rw[h,hc1] at hge2;omega
  have ⟨c1,c2⟩:=ha r hrF r0 hr0 hd;rcases c1 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;rw[hu,ms] at hx2;have he:u∈r.1:=hx2 ▸ hx1;rcases c2 with ⟨y,hy⟩;have ⟨hy1,hy2⟩:=mem_inter.mp hy;rw[hv,ms] at hy1;have hf:v∈r.2:=hy1 ▸ hy2;have hh:=(mf.mp hrF).2.1;exact ⟨he,hf,dl.mp hh he,disjoint_right.mp hh hf⟩
 refine ⟨u,v,m,l,q,s,o,p,t,z,hHu,hc,?_,?_,?_,?_,?_,?_⟩
 · intro r1 h1 r2 h2 heq;have m1:=hc r1 h1;have m2:=hc r2 h2;exact Prod.ext
    (by rw[← insert_erase m1.1,← insert_erase m2.1];exact congrArg (insert u) (congrArg Prod.fst heq))
    (by rw[← insert_erase m1.2.1,← insert_erase m2.2.1];exact congrArg (insert v) (congrArg Prod.snd heq))
 · intro g hg;rcases mi.mp hg with ⟨r,hr,rfl⟩
   have mr:=hc r hr;have br:=(v7 hA hinj hbA haA hba).1 r (mf.mp hr).1;exact ⟨fun x hx=>me.mpr ⟨fun h=>mr.2.2.2 (h ▸ qme hx),me.mpr ⟨(me.mp hx).1,br.1 (qme hx)⟩⟩,
    fun x hx=>me.mpr ⟨(me.mp hx).1,me.mpr ⟨fun h=>mr.2.2.1 (h ▸ qme hx),br.2.1 (qme hx)⟩⟩,
    br.2.2.1.mono (es _ _) (es _ _)⟩
 · intro g1 hg1 g2 hg2 c
   rcases mi.mp hg1 with ⟨r1,h1,rfl⟩;rcases mi.mp hg2 with ⟨r2,h2,rfl⟩
   have h12:r1≠ r2:=fun h=>c (by rw[h])
   have ⟨c1,c2⟩:=ha r1 (mf.mp h1).1 r2 (mf.mp h2).1 h12;have m1:=hc r1 h1;have m2:=hc r2 h2;refine ⟨?_,?_⟩
   · rcases c1 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;exact ⟨x,mem_inter.mpr ⟨me.mpr ⟨fun h=>m2.2.2.1 (h ▸ hx2),hx1⟩,me.mpr ⟨fun h=>m1.2.2.2 (h ▸ hx1),hx2⟩⟩⟩
   · rcases c2 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;exact ⟨x,mem_inter.mpr ⟨me.mpr ⟨fun h=>m1.2.2.1 (h ▸ hx2),hx1⟩,me.mpr ⟨fun h=>m2.2.2.2 (h ▸ hx1),hx2⟩⟩⟩
 · intro g hg;rcases mi.mp hg with ⟨r,hr,rfl⟩;have mr:=hc r hr;have br:=(v7 hA hinj hbA haA hba).1 r (mf.mp hr).1;have s1:=as2 r.1 id mr.1;dsimp[id] at s1;have s2:=as2 r.2 id mr.2.1;dsimp[id] at s2;dsimp only;linear_combination br.2.2.2.1+s1 - s2 - z
 · intro g hg;rcases mi.mp hg with ⟨r,hr,rfl⟩;have mr:=hc r hr;have ⟨hrF,hge2⟩:=mf.mp hr;have br:=(v7 hA hinj hbA haA hba).1 r hrF;dsimp only;rw[cem mr.1,cem mr.2.1];omega
 · intro r hr;have mr:=hc r hr;have ⟨hrF,hge2⟩:=mf.mp hr;have br:=(v7 hA hinj hbA haA hba).1 r hrF;have c1:=cem mr.1;have c2:=cem mr.2.1;refine ⟨c1,c2,?_⟩;unfold z4;dsimp only
   have hp:(4:ℚ)^#r.1=(2:ℚ)^(2*#r.1):=by rw[show (4:ℚ)=2^2 by norm_num,← pow_mul]
   rw[c1,c2,hp,show #r.1 - 1+(#r.2 - 1)=2*#r.1 - 2 by omega]
   have hj:(2:ℚ)^(2*#r.1)=4*(2:ℚ)^(2*#r.1 - 2):=by
    have:2*#r.1=2+(2*#r.1 - 2):=by omega
    rw[this,pow_add];norm_num
   rw[hj];field_simp
lemma w5 {M:ℕ} (hM:0< M) {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 (hm:mT A b a=-1∨mT A b a=0) :
 let η:ℕ:=if mT A b a=0 then 1 else 0
 ∑ r∈hX A b a,
  (1:ℚ) / (Nat.choose (2*#r.1 - eT b a r - 2*η)
   (#r.1 - η - (if eT b a r=2 then 1 else 0)):ℚ)≤1:=by
 intro η;have c:hX A b a⊆fE A b a:=fsu _ _;have d:z3 (hX A b a):=fun r1 h1 r2 h2 hne=>
  (v7 hA hinj hbA haA hba).2.1 r1 (c h1) r2 (c h2) hne
 have e:=wH hA hbA haA hba c d;rcases hm with hm1 | hm0
 · have hη0:η=0:=by dsimp[η];simp[hm1]
   rw[hη0];have f:=vQ hM ((es _ _).trans (es _ _)) hA hinj e.2.1 e.2.2;rw[sum_image e.1] at f;refine le_trans (le_of_eq (sum_congr rfl fun r hr=>?_)) f;have br:=(v7 hA hinj hbA haA hba).1 r (c hr);unfold z5;dsimp only
   have c1:#(r.1.erase b)=#r.1 - if b∈r.1 then 1 else 0:=by
    by_cases hb:b∈r.1 <;> simp[hb,cem]
   have c2:#(r.2.erase a)=#r.2 - if a∈r.2 then 1 else 0:=by
    by_cases ha:a∈r.2 <;> simp[ha,cem]
   have j:#(r.1.erase b)+#(r.2.erase a)=2*#r.1 - eT b a r:=by
    have hl:=br.2.2.2.2.1;unfold eT;split_ifs at c1 c2 ⊢ <;> omega
   rw[j,Nat.sub_zero];simp only[Nat.sub_zero];congr 2;unfold eT;have k:=(mf.mp hr).2;have hl:=br.2.2.2.2.1;by_cases hb:b∈r.1 <;> by_cases ha:a∈r.2
   · simp only[hb,ha,itt,Nat.reduceAdd] at c1 ⊢;rw[c1]
   · simp only[hb,ha,itt,itf,add_zero,Nat.reduceEqDiff] at c1 ⊢
     rw[c1,Nat.sub_zero,show 2*#r.1 - 1=#r.1+(#r.1 - 1) by omega,Nat.choose_symm_add]
   · simp only[hb,ha,itt,itf,za0,Nat.reduceEqDiff] at c1 ⊢;rw[c1]
   · simp only[hb,ha,itf,add_zero,Nat.reduceEqDiff] at c1 ⊢;rw[c1]
 · have hη1:η=1:=by dsimp[η];simp[hm0]
   rw[hη1];rcases vN hA hinj hbA haA hba hm0 with ⟨u,v,_,_,hub,hua,hvb,hva,_,_,_,hmem,_⟩
   let g:SRow (ZMod M)→ SRow (ZMod M):=fun r=>((r.1.erase b).erase u,(r.2.erase a).erase v)
   have l:Set.InjOn g (hX A b a:Set (SRow (ZMod M))):=by
    intro r1 h1 r2 h2 heq;have m1:=hmem r1 h1;have m2:=hmem r2 h2;have m:u∈r1.1.erase b:=me.mpr ⟨hub,m1.1⟩;have n:u∈r2.1.erase b:=me.mpr ⟨hub,m2.1⟩;have o:v∈r1.2.erase a:=me.mpr ⟨hva,m1.2.1⟩;have p:v∈r2.2.erase a:=me.mpr ⟨hva,m2.2.1⟩
    have q:r1.1.erase b=r2.1.erase b:=by rw[← insert_erase m,← insert_erase n];exact congrArg (insert u) (congrArg Prod.fst heq)
    have s:r1.2.erase a=r2.2.erase a:=by rw[← insert_erase o,← insert_erase p];exact congrArg (insert v) (congrArg Prod.snd heq)
    exact e.1 h1 h2 (Prod.ext q s)
   have t:∀ r' ∈(hX A b a).image g,r'.1⊆A∧r'.2⊆A∧Disjoint r'.1 r'.2:=by
    intro r' hr';rcases mi.mp hr' with ⟨r,hr,rfl⟩;have br:=(v7 hA hinj hbA haA hba).1 r (c hr);exact ⟨((es _ _).trans (es _ _)).trans br.1,
     ((es _ _).trans (es _ _)).trans br.2.1,
     br.2.2.1.mono ((es _ _).trans (es _ _)) ((es _ _).trans (es _ _))⟩
   have w:z3 ((hX A b a).image g):=by
    intro r1' h1' r2' h2' hne;rcases mi.mp h1' with ⟨r1,h1,rfl⟩;rcases mi.mp h2' with ⟨r2,h2,rfl⟩;have y:r1≠ r2:=fun h=>hne (congrArg g h);have ⟨hc1,hc2⟩:=e.2.2 _ (mi2 _ h1) _ (mi2 _ h2) (fun h=>y (e.1 h1 h2 h));have m1:=hmem r1 h1;have m2:=hmem r2 h2;refine ⟨?_,?_⟩
    · rcases hc1 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx
      exact ⟨x,mem_inter.mpr ⟨me.mpr ⟨fun h=>m2.2.2.1 (h ▸ qme hx2),hx1⟩,
       me.mpr ⟨fun h=>m1.2.2.2 (h ▸ qme hx1),hx2⟩⟩⟩
    · rcases hc2 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx
      exact ⟨x,mem_inter.mpr ⟨me.mpr ⟨fun h=>m1.2.2.1 (h ▸ qme hx2),hx1⟩,
       me.mpr ⟨fun h=>m2.2.2.2 (h ▸ qme hx1),hx2⟩⟩⟩
   have f:=vQ hM (Finset.Subset.refl A) hA hinj t w;rw[sum_image l] at f;refine le_trans (le_of_eq (sum_congr rfl fun r hr=>?_)) f;have br:=(v7 hA hinj hbA haA hba).1 r (c hr);have mr:=hmem r hr;have m:u∈r.1.erase b:=me.mpr ⟨hub,mr.1⟩;have o:v∈r.2.erase a:=me.mpr ⟨hva,mr.2.1⟩
   have c1:#(g r).1=#r.1 - 1 - if b∈r.1 then 1 else 0:=by
    dsimp[g];rw[cem m];by_cases hb:b∈r.1
    · rw[if_pos hb,cem hb]
    · rw[if_neg hb,erase_eq_of_notMem hb];rfl
   have c2:#(g r).2=#r.2 - 1 - if a∈r.2 then 1 else 0:=by
    dsimp[g];rw[cem o];by_cases ha:a∈r.2
    · rw[if_pos ha,cem ha]
    · rw[if_neg ha,erase_eq_of_notMem ha];rfl
   unfold z5
   have j:#(g r).1+#(g r).2=2*#r.1 - eT b a r - 2*1:=by
    unfold eT;have k:=(mf.mp hr).2;have hl:=br.2.2.2.2.1;split_ifs at c1 c2 ⊢ <;> omega
   rw[j];congr 2;unfold eT;have k:=(mf.mp hr).2;have hl:=br.2.2.2.2.1;by_cases hb:b∈r.1 <;> by_cases ha:a∈r.2
   · simp only[hb,ha,itt,Nat.reduceAdd] at c1 ⊢;rw[c1]
   · simp only[hb,ha,itt,itf,add_zero,Nat.reduceEqDiff] at c1 ⊢
     rw[c1,Nat.sub_zero,show #r.1 - 1 - 1=#r.1 - 2 by omega,show 2*#r.1 - 1 - 2=(#r.1 - 1)+(#r.1 - 2) by omega];exact Nat.choose_symm_add
   · simp only[hb,ha,itt,itf,za0,Nat.reduceEqDiff] at c1 ⊢;rw[c1]
   · simp only[hb,ha,itf,add_zero,Nat.reduceEqDiff] at c1 ⊢;rw[c1]
lemma vR {M:ℕ} (hM:0< M) {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 (hm0:mT A b a=0) (hj01:pJ A b a=0∨pJ A b a=1) :
 let Fhi:=hX A b a
 let M2:=#(Fhi.filter fun r=>#r.1=2)
 let M3:=#(Fhi.filter fun r=>#r.1=3)
 let F:= ∑ r∈Fhi,(1:ℚ) / (4:ℚ)^#r.1
 M2≤1∧
 M3+2*M2≤3 - (pJ A b a).toNat∧
 F≤(67 / 256:ℚ) / 4+(1 / 12 - (67 / 256:ℚ) / 4)*(M2:ℚ)∧
 F+((3 / 512:ℚ) / 4)*(M3:ℚ)≤(67 / 256+3 / 512:ℚ) / 4+(1 / 12 - (67 / 256:ℚ) / 4)*(M2:ℚ):=by
 intro Fhi M2 M3 F;rcases vN hA hinj hbA haA hba hm0 with ⟨u,v,huA,hvA,hub,hua,hvb,hva,huv,hsum_m,_,hmem,hf_inj,hG_sub,hG_cr,hG_disp,hG_bal,hG_mass⟩
 let f:SRow (ZMod M)→ SRow (ZMod M):=fun r=>(r.1.erase u,r.2.erase v)
 let G:=Fhi.image f
 have c:(A.erase u).erase v⊆A:=(es _ _).trans (es _ _)
 have h2vu:2*(v - u)≠0:=fun h=>huv (hinj huA hvA (by linear_combination -h))
 have d:F=(1 / 4:ℚ)* ∑ g∈G,z4 g:=by
  rw[sum_image hf_inj,mul_sum]
  exact sum_congr rfl fun r hr=>by rw[(hG_mass r hr).2.2];ring
 have e:M2=#(G.filter fun g=>#g.1=1):=by
  dsimp[M2,G];refine card_bij (fun r _ => f r)
   (fun r hr=>let ⟨hrF,hc⟩:=mf.mp hr
    mf.mpr ⟨mi2 f hrF,by rw[(hG_mass r hrF).1,hc]⟩)
   (fun r1 h1 r2 h2 heq=>hf_inj (mf.mp h1).1 (mf.mp h2).1 heq)
   (fun g hg=>by
    rcases mf.mp hg with ⟨hgG,hc⟩;rcases mi.mp hgG with ⟨r,hr,rfl⟩;have c1:=(hG_mass r hr).1;have j:=(mf.mp hr).2;have l:#(f r).1=1:=hc;rw[c1] at l
    exact ⟨r,mf.mpr ⟨hr,by omega⟩,rfl⟩)
 have n:M3=#(G.filter fun g=>#g.1=2):=by
  dsimp[M3,G];refine card_bij (fun r _ => f r)
   (fun r hr=>let ⟨hrF,hc⟩:=mf.mp hr
    mf.mpr ⟨mi2 f hrF,by rw[(hG_mass r hrF).1,hc]⟩)
   (fun r1 h1 r2 h2 heq=>hf_inj (mf.mp h1).1 (mf.mp h2).1 heq)
   (fun g hg=>by
    rcases mf.mp hg with ⟨hgG,hc⟩;rcases mi.mp hgG with ⟨r,hr,rfl⟩;have c1:=(hG_mass r hr).1;have j:=(mf.mp hr).2;have l:#(f r).1=2:=hc;rw[c1] at l
    exact ⟨r,mf.mpr ⟨hr,by omega⟩,rfl⟩)
 have o:M2≤1:=by
  rw[e];refine card_le_one.mpr fun r1 h1 r2 h2=>?_
  by_contra hv
  have ⟨h1G,c11⟩:=mf.mp h1;have ⟨h2G,c21⟩:=mf.mp h2;have c12:#r1.2=1:=(hG_bal r1 h1G).1.symm.trans c11;have c22:#r2.2=1:=(hG_bal r2 h2G).1.symm.trans c21;rcases ce1.mp c11 with ⟨x1,hx1⟩;rcases ce1.mp c12 with ⟨y1,hy1⟩;rcases ce1.mp c21 with ⟨x2,hx2⟩;rcases ce1.mp c22 with ⟨y2,hy2⟩;have ⟨hc1,hc2⟩:=hG_cr r1 h1G r2 h2G hv;rcases hc1 with ⟨z1,hz1⟩;have p:=mem_inter.mp hz1;rw[hx1,hy2,ms,ms] at p;rcases hc2 with ⟨z2,hz2⟩;have q:=mem_inter.mp hz2;rw[hx2,hy1,ms,ms] at q;have s:x1=y2:=p.1.symm.trans p.2;have t:x2=y1:=q.1.symm.trans q.2
  have hs1:x1 - y1=2*(v - u):=by have:=hG_disp r1 h1G;rw[hx1,hy1,ssn,ssn] at this;exact this
  have hf:x2 - y2=2*(v - u):=by have:=hG_disp r2 h2G;rw[hx2,hy2,ssn,ssn] at this;exact this
  have hxy:=hinj (c ((hG_sub r1 h1G).1 (hx1 ▸ ms2 x1)))
   (c ((hG_sub r1 h1G).2.1 (hy1 ▸ ms2 y1)))
   (by rw[← s,t] at hf;linear_combination hs1 - hf)
  have h1x:x1∈r1.1:=by rw[hx1];exact ms2 x1
  have h2x:x1∈r1.2:=by rw[hy1,← hxy];exact ms2 x1
  exact dl.mp (hG_sub r1 h1G).2.2 h1x h2x
 have hk:M3+2*M2≤3 - (pJ A b a).toNat:=by
  rcases hj01 with hj0 | hj1
  · rw[hj0]
    have hl:M2=0∨M2=1:=by omega
    rcases hl with h0 | h1
    · have hm:∀ g∈G,#g.1=#g.2∧2≤#g.1:=fun g hg=>by
       have ⟨he,hg1⟩:=hG_bal g hg;refine ⟨he,?_⟩;by_contra hlt;rw[e] at h0
       exact absurd (cez.mp h0) (nonempty_iff_ne_empty.mp ⟨g,mf.mpr ⟨hg,by omega⟩⟩)
      have hn:=(vH hM c hA hinj hG_sub hG_cr hG_disp hm).1;rw[← n] at hn;omega
    ·
     rw[e] at h1;rcases ce1.mp h1 with ⟨g0,hg0⟩
     have ho:=mf.mp (show g0∈G.filter (fun g=>#g.1=1) by rw[hg0];simp)
     have hp:=ho.1;have hq:=ho.2;have ht:#g0.2=1:=(hG_bal g0 hp).1.symm.trans hq;rcases ce1.mp hq with ⟨x,hx⟩;rcases ce1.mp ht with ⟨y,hy⟩
     let G2:=G.filter fun g=>#g.1=2
     let f2:SRow (ZMod M)→ SRow (ZMod M):=fun g=>(g.1.erase y,g.2.erase x)
     have hu:∀ g∈G2,y∈g.1∧x∈g.2∧y∉g.2∧x∉g.1:=fun g hg=>by
      have ⟨hgG,hc⟩:=mf.mp hg
      have hv:g≠ g0:=fun h=>by rw[h,hq] at hc;omega
      have ⟨c1,c2⟩:=hG_cr g hgG g0 hp hv;rcases c1 with ⟨z,hz⟩;have ⟨hz1,hz2⟩:=mem_inter.mp hz;rw[hy,ms] at hz2;rcases c2 with ⟨w,hw⟩;have ⟨hw1,hw2⟩:=mem_inter.mp hw;rw[hx,ms] at hw1;have hy1:y∈g.1:=hz2 ▸ hz1;have hx2:x∈g.2:=hw1 ▸ hw2;exact ⟨hy1,hx2,dl.mp (hG_sub g hgG).2.2 hy1,disjoint_right.mp (hG_sub g hgG).2.2 hx2⟩
     have hac:#G2≤1:=card_le_one.mpr fun g1 h1' g2 h2' =>by
      by_contra hv
      have m1:=hu g1 h1';have m2:=hu g2 h2'
      have c11:#(g1.1.erase y)=1:=by rw[cem m1.1,(mf.mp h1').2]
      have c12:#(g1.2.erase x)=1:=by rw[cem m1.2.1,← (hG_bal g1 (mf.mp h1').1).1,(mf.mp h1').2]
      have c21:#(g2.1.erase y)=1:=by rw[cem m2.1,(mf.mp h2').2]
      have c22:#(g2.2.erase x)=1:=by rw[cem m2.2.1,← (hG_bal g2 (mf.mp h2').1).1,(mf.mp h2').2]
      rcases ce1.mp c11 with ⟨p1,hp1⟩;rcases ce1.mp c12 with ⟨q1,hq1⟩;rcases ce1.mp c21 with ⟨p2,hp2⟩;rcases ce1.mp c22 with ⟨q2,hq2⟩;have ⟨hc1,hc2⟩:=hG_cr g1 (mf.mp h1').1 g2 (mf.mp h2').1 hv;rcases hc1 with ⟨z,hz⟩;have ⟨hz1,hz2⟩:=mem_inter.mp hz;have had:z=p1:=ms.mp (hp1 ▸ me.mpr ⟨fun h=>m2.2.2.1 (h ▸ hz2),hz1⟩);have hae:z=q2:=ms.mp (hq2 ▸ me.mpr ⟨fun h=>m1.2.2.2 (h ▸ hz1),hz2⟩);rcases hc2 with ⟨w,hw⟩;have ⟨hw1,hw2⟩:=mem_inter.mp hw;have haf:w=p2:=ms.mp (hp2 ▸ me.mpr ⟨fun h=>m1.2.2.1 (h ▸ hw2),hw1⟩);have hag:w=q1:=ms.mp (hq1 ▸ me.mpr ⟨fun h=>m2.2.2.2 (h ▸ hw1),hw2⟩)
      have sd0:x - y=2*(v - u):=by have:=hG_disp g0 hp;rw[hx,hy,ssn,ssn] at this;exact this
      have sd1:p1 - q1=2*(x - y):=by
       have:=hG_disp g1 (mf.mp h1').1
       have s1:=as2 g1.1 id m1.1;dsimp[id] at s1;have s2:=as2 g1.2 id m1.2.1;dsimp[id] at s2;rw[hp1,ssn] at s1;rw[hq1,ssn] at s2
       linear_combination this+s1 - s2 - sd0
      have sd2:p2 - q2=2*(x - y):=by
       have:=hG_disp g2 (mf.mp h2').1
       have s1:=as2 g2.1 id m2.1;dsimp[id] at s1;have s2:=as2 g2.2 id m2.2.1;dsimp[id] at s2;rw[hp2,ssn] at s1;rw[hq2,ssn] at s2
       linear_combination this+s1 - s2 - sd0
      have hp1A:p1∈A:=c ((hG_sub g1 (mf.mp h1').1).1 (qme (hp1 ▸ ms2 p1)));have hq1A:q1∈A:=c ((hG_sub g1 (mf.mp h1').1).2.1 (qme (hq1 ▸ ms2 q1)))
      have hpq:=hinj hp1A hq1A (by rw[← had.symm.trans hae,← hag.symm.trans haf] at sd2;linear_combination sd1 - sd2)
      exact dl.mp (hG_sub g1 (mf.mp h1').1).2.2
       (qme (hp1 ▸ ms2 p1))
       (qme (show p1∈g1.2.erase x by rw[hq1,hpq];simp))
     have hM3_eq':M3=#G2:=n;omega
  · rw[hj1];have hak:∀ b' a':ZMod M,b' ∈A→ a' ∈A→ b' ≠ a' → mT A b' a' =0→
     #(oA A b' a')=1→
     #((hX A b' a').filter fun r=>#r.1=3)+2*#((hX A b' a').filter fun r=>#r.1=2)≤2:=by
     intro b' a' hb' ha' hne' hm0' hh1;rcases vN hA hinj hb' ha' hne' hm0' with ⟨u',v',hu'A,hv'A,_,ha'u',_,hv'a',huv',hsm',hHu',hmem',hf'_inj,hG'_sub,hG'_cr,hG'_disp,hG'_bal,hG'_mass⟩
     have hal:∀ r∈hX A b' a',a' ∈r.2:=fun r hr=>by
      rcases cp.mp (by rw[hh1];omega) with ⟨w,hw⟩;have ham:w=u':=ms.mp (hHu' hw);rcases (vm hA hb' ha' hne' (mf.mp hr).1).1 with hay | hsub
      · exact hay
      · exact absurd (hsub hw) (by rw[ham];exact (hmem' r hr).2.2.1)
     let f':SRow (ZMod M)→ SRow (ZMod M):=fun r=>(r.1.erase u',(r.2.erase v').erase a')
     have han:Set.InjOn f' (hX A b' a':Set (SRow (ZMod M))):=fun r1 h1 r2 h2 heq=>by
      have ha1:a' ∈r1.2.erase v':=me.mpr ⟨Ne.symm hv'a',hal r1 h1⟩;have ha2:a' ∈r2.2.erase v':=me.mpr ⟨Ne.symm hv'a',hal r2 h2⟩;have h1e:r1.1.erase u' =r2.1.erase u':=congrArg Prod.fst heq
      have h2e:r1.2.erase v' =r2.2.erase v':=by
       rw[← insert_erase ha1,← insert_erase ha2];exact congrArg (insert a') (congrArg Prod.snd heq)
      exact hf'_inj h1 h2 (Prod.ext h1e h2e)
     let G':=(hX A b' a').image f'
     have has:∀ g∈G',g.1⊆A∧g.2⊆A∧Disjoint g.1 g.2:=fun g hg=>by
      rcases mi.mp hg with ⟨r,hr,rfl⟩;have br:=(v7 hA hinj hb' ha' hne').1 r (mf.mp hr).1;exact ⟨(es _ _).trans br.1,((es _ _).trans (es _ _)).trans br.2.1,
       br.2.2.1.mono (es _ _) ((es _ _).trans (es _ _))⟩
     have hat:z3 G':=fun g1 h1 g2 h2 hv=>by
      rcases mi.mp h1 with ⟨r1,hr1,rfl⟩;rcases mi.mp h2 with ⟨r2,hr2,rfl⟩;have h12:r1≠ r2:=fun h=>hv (congrArg f' h);have ⟨c1,c2⟩:=hG'_cr _ (mi2 _ hr1) _ (mi2 _ hr2) (fun h=>h12 (hf'_inj hr1 hr2 h));have hav:=(vg hA hb' ha' hne' (mf.mp hr1).1).2;have haw:=(vg hA hb' ha' hne' (mf.mp hr2).1).2;refine ⟨?_,?_⟩
      · rcases c1 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;exact ⟨x,mem_inter.mpr ⟨hx1,me.mpr ⟨fun h=>hav (h ▸ qme hx1),hx2⟩⟩⟩
      · rcases c2 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;exact ⟨x,mem_inter.mpr ⟨hx1,me.mpr ⟨fun h=>haw (h ▸ qme hx1),hx2⟩⟩⟩
     have hax:∀ g∈G',∑ x∈g.1,x - ∑ x∈g.2,x=2*(v' - u')+a':=fun g hg=>by
      rcases mi.mp hg with ⟨r,hr,rfl⟩;have hs:=hG'_disp _ (mi2 _ hr);have hay:a' ∈r.2.erase v':=me.mpr ⟨Ne.symm hv'a',hal r hr⟩;have sa:=as2 (r.2.erase v') id hay;dsimp[id] at sa;dsimp[f'];linear_combination hs - sa
     have haz:∀ g∈G',#g.1=#g.2+1∧1≤#g.1:=fun g hg=>by
      rcases mi.mp hg with ⟨r,hr,rfl⟩;have m:=hG'_mass r hr;have j:=(mf.mp hr).2;have hay:a' ∈r.2.erase v':=me.mpr ⟨Ne.symm hv'a',hal r hr⟩;dsimp[f'];rw[cem hay,m.1,m.2.1];have:=(v7 hA hinj hb' ha' hne').1 r (mf.mp hr).1 |>.2.2.2.2.1;omega
     by_cases hm1:#(G'.filter fun g=>#g.1=1)=0
     · have hge1:∀ g∈G',#g.1=#g.2+1∧1≤#g.2:=fun g hg=>by
        have ⟨he,hg1⟩:=haz g hg;refine ⟨he,?_⟩;by_contra hlt
        exact absurd (cez.mp hm1) (nonempty_iff_ne_empty.mp ⟨g,mf.mpr ⟨hg,by omega⟩⟩)
       have h21:=(w2 hM (subset_refl A) hA hinj has hat hax hge1).1
       have hM2_0:#((hX A b' a').filter fun r=>#r.1=2)=0:=by
        rw[cez];ext r;simp only[mf,notMem_empty,iff_false]
        rintro ⟨hr,hc⟩
        have:f' r∈G'.filter fun g=>#g.1=1:=mf.mpr ⟨mi2 f' hr,by dsimp[f'];rw[(hG'_mass r hr).1,hc]⟩
        exact absurd (cez.mp hm1) (nonempty_iff_ne_empty.mp ⟨f' r,this⟩)
       have hM3_le2:#((hX A b' a').filter fun r=>#r.1=3)≤2:=by
        refine le_trans ?_ h21
        refine card_le_card_of_injOn f' (fun r hr=>let ⟨hrF,hc⟩:=mf.mp hr
         have hsz:=haz (f' r) (mi2 f' hrF)
         have hc1:#(f' r).1=2:=by dsimp[f'];rw[(hG'_mass r hrF).1,hc]
         mf.mpr ⟨mi2 f' hrF,hc1,by omega⟩)
         (fun r1 h1 r2 h2 heq=>han (mf.mp h1).1 (mf.mp h2).1 heq)
       omega
     ·
      rcases cp.mp (Nat.pos_of_ne_zero hm1) with ⟨g0,hg0⟩;have ⟨hg0G,hg0c1⟩:=mf.mp hg0
      have hbe:#g0.2=0:=by have:=haz g0 hg0G;omega
      have hbf:∀ g∈G',g=g0:=fun g hg=>by
       by_contra hv
       rcases (hat g hg g0 hg0G hv).1 with ⟨x,hx⟩
       have:=(mem_inter.mp hx).2;rw[cez.mp hbe] at this;exact notMem_empty _ this
      have hbg:#G' =1:=le_antisymm (card_le_one.mpr fun a ha b hb=>(hbf a ha).trans (hbf b hb).symm) (cp.mpr ⟨g0,hg0G⟩)
      have hM3_0:#((hX A b' a').filter fun r=>#r.1=3)=0:=by
       rw[cez];ext r;simp only[mf,notMem_empty,iff_false]
       rintro ⟨hr,hc⟩
       have hfe:=hbf (f' r) (mi2 f' hr)
       have:#(f' r).1=1:=by rw[hfe,hg0c1]
       dsimp[f'] at this;rw[(hG'_mass r hr).1,hc] at this;omega
      have hM2_le:#((hX A b' a').filter fun r=>#r.1=2)≤1:=by
       rw[← card_image_of_injOn (fun r1 h1 r2 h2=>han (mf.mp h1).1 (mf.mp h2).1)];exact (clc (Finset.image_subset_image (fsu _ _))).trans_eq hbg
      omega
    have hnb:¬ ((oA A b a).Nonempty∧(oA A a b).Nonempty):=by
     intro hb';unfold pJ at hj1;rw[if_pos hb'] at hj1;omega
    unfold pJ at hj1;rw[if_neg hnb] at hj1;by_cases h1:(oA A b a).Nonempty
    · have he2:oA A a b=∅:=nne2.mp fun h2=>hnb ⟨h1,h2⟩
      rw[he2,card_empty] at hj1;exact hak b a hbA haA hba hm0 (by omega)
    · have he1:oA A b a=∅:=nne2.mp h1
      rw[he1,card_empty] at hj1;have hbl:∀ k:ℕ,#((hX A b a).filter fun r=>#r.1=k)=#((hX A a b).filter fun r=>#r.1=k):=fun k=>
       card_bij (fun r _ => r.swap)
        (fun r hr=>by
         rcases mf.mp hr with ⟨hrH,hc⟩;rcases mf.mp hrH with ⟨hrF,j⟩;rcases mf.mp hrF with ⟨hpr,hdis,hv,hlen,hsum⟩;have ⟨h1A,h2A⟩:=mem_product.mp hpr
         exact mf.mpr ⟨mf.mpr ⟨mf.mpr ⟨mem_product.mpr ⟨h2A,h1A⟩,hdis.symm,cp.mp (by change 0<#r.2;rw[← hlen];exact cp.mpr hv),hlen.symm,hsum.symm⟩,by show 2≤#r.2;rw[← hlen];exact j⟩,by show #r.2=k;rw[← hlen];exact hc⟩)
        (fun _ _ _ _ h=>Prod.swap_injective h)
        (fun r hr=>by
         rcases mf.mp hr with ⟨hrH,hc⟩;rcases mf.mp hrH with ⟨hrF,j⟩;rcases mf.mp hrF with ⟨hpr,hdis,hv,hlen,hsum⟩;have ⟨h2A,h1A⟩:=mem_product.mp hpr
         exact ⟨r.swap,mf.mpr ⟨mf.mpr ⟨mf.mpr ⟨mem_product.mpr ⟨h1A,h2A⟩,hdis.symm,cp.mp (by change 0<#r.2;rw[← hlen];exact cp.mpr hv),hlen.symm,hsum.symm⟩,by show 2≤#r.2;rw[← hlen];exact j⟩,by show #r.2=k;rw[← hlen];exact hc⟩,Prod.swap_swap r⟩)
      have hM3s:=hbl 3;have hM2s:=hbl 2;have hms:=(vx hA hinj hbA haA hba).trans hm0
      dsimp[M3,M2];rw[hM3s,hM2s];exact hak a b haA hbA hba.symm hms (by omega)
 have hbp:F≤(67 / 256:ℚ) / 4+(1 / 12 - (67 / 256:ℚ) / 4)*(M2:ℚ)∧
  F+((3 / 512:ℚ) / 4)*(M3:ℚ)≤(67 / 256+3 / 512:ℚ) / 4+(1 / 12 - (67 / 256:ℚ) / 4)*(M2:ℚ):=by
  have hl:M2=0∨M2=1:=by omega
  rcases hl with h0 | h1
  · have hm:∀ g∈G,#g.1=#g.2∧2≤#g.1:=fun g hg=>by
     have ⟨he,hg1⟩:=hG_bal g hg;refine ⟨he,?_⟩;by_contra hlt;rw[e] at h0
     exact absurd (cez.mp h0) (nonempty_iff_ne_empty.mp ⟨g,mf.mpr ⟨hg,by omega⟩⟩)
    have ⟨_,hG1,hG2⟩:=vH hM c hA hinj hG_sub hG_cr hG_disp hm;rw[h0,d];rw[← n] at hG2;constructor <;> norm_num at hG1 hG2 ⊢ <;> linarith
  · have hbq:=wB hM c hA hinj hG_sub hG_cr hG_disp hG_bal
    have hac:M3≤1:=by have:=hk;omega
    have hM3q:(M3:ℚ)≤1:=by exact_mod_cast hac
    rw[h1,d];constructor <;> norm_num at hbq ⊢ <;> linarith
 exact ⟨o,hk,hbp.1,hbp.2⟩
lemma vP {M:ℕ} (hM:0< M) {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 (_hm:mT A b a=-1) {j:ℕ} (hj1:1≤ j) (hHc:#(oA A b a)=j) :
 let Fhi:=hX A b a
 let Fprop:=Fhi.filter fun r=>eT b a r=0
 let Fend:=Fhi.filter fun r=>a∈r.2
 let Lj:ℚ:=if j=1 then 9 / 64 else 1 / (2:ℚ)^(j+2)
 (∑ r∈Fprop,(1:ℚ) / (Nat.choose (2*#r.1 - j) #r.1:ℚ)≤1)∧
 (∑ r∈Fprop,(1:ℚ) / (4:ℚ)^#r.1≤ Lj)∧
 (∑ r∈Fend,(1:ℚ) / (4:ℚ)^#r.1≤9 / 64)∧
 (#(Fend.filter fun r=>#r.1=2)≤2):=by
 intro Fhi Fprop Fend Lj
 let H:=oA A b a
 have c:Fhi⊆fE A b a:=fsu _ _;have d:=(v7 hA hinj hbA haA hba).2.1
 have e:∀ r∈Fprop,r.1⊆A∧r.2⊆A∧Disjoint r.1 r.2:=fun r hr=>by
  have b_:=(v7 hA hinj hbA haA hba).1 r (c (mf.mp hr).1);exact ⟨b_.1,b_.2.1,b_.2.2.1⟩
 have h:z3 Fprop:=fun r1 h1 r2 h2 hne=>
  d r1 (c (mf.mp h1).1) r2 (c (mf.mp h2).1) hne
 have k:∀ r∈Fprop,H⊆r.2:=fun r hr=>by
  have ⟨hrH,ht0⟩:=mf.mp hr
  have l:a∉r.2:=by unfold eT at ht0;split_ifs at ht0 <;> first | omega | assumption | exact ⟨‹_›,‹_›⟩
  exact (vm hA hbA haA hba (c hrH)).1.resolve_left l
 have m:=za e h fun r hr=>
  dl.mpr fun x hx1 hxH=>dl.mp (e r hr).2.2 hx1 (k r hr hxH)
 have n: ∑ r∈Fprop,(1:ℚ) / (Nat.choose (2*#r.1 - j) #r.1:ℚ)≤1:=by
  have o:=vQ hM sds hA hinj m.2.1 m.2.2;rw[sum_image m.1] at o;refine le_trans (le_of_eq (sum_congr rfl fun r hr=>?_)) o;have hl:=(v7 hA hinj hbA haA hba).1 r (c (mf.mp hr).1) |>.2.2.2.2.1;have hc:=csa (k r hr);rw[hHc] at hc
  unfold z5;dsimp only;rw[show #r.1+#(r.2\H)=2*#r.1 - j by omega]
 have p: ∑ r∈Fprop,(1:ℚ) / (4:ℚ)^#r.1≤ Lj:=by
  have q: ∑ r∈Fprop,(1:ℚ) / (4:ℚ)^#r.1=
   (1 / (2:ℚ)^j)* ∑ g∈Fprop.image (fun r=>(r.1,r.2\H)),z4 g:=by
   rw[sum_image m.1,mul_sum];refine sum_congr rfl fun r hr=>?_;have hl:=(v7 hA hinj hbA haA hba).1 r (c (mf.mp hr).1) |>.2.2.2.2.1;have hc:=csa (k r hr);rw[hHc] at hc;unfold z4;dsimp only
   have hp:(4:ℚ)^#r.1=(2:ℚ)^(2*#r.1):=by rw[show (4:ℚ)=2^2 by norm_num,← pow_mul]
   rw[hp,show 2*#r.1=j+(#r.1+#(r.2\H)) by omega,pow_add];field_simp
  rw[q];by_cases h1:j=1
  · dsimp[Lj];rw[if_pos h1,h1]
    have hg1: ∑ g∈Fprop.image (fun r=>(r.1,r.2\H)),z4 g≤9 / 32:=
     (w2 hM sds hA hinj m.2.1 m.2.2
      (δ:=2*(a - b)+ ∑ x∈H,x)
      (fun g hg=>by
       rcases mi.mp hg with ⟨r,hr,rfl⟩;have hd:=(v7 hA hinj hbA haA hba).1 r (c (mf.mp hr).1) |>.2.2.2.1;have hs:=sum_sdiff (k r hr) (f:=id);dsimp[id] at hs ⊢
       linear_combination hd - hs)
      (fun g hg=>by
       rcases mi.mp hg with ⟨r,hr,rfl⟩;have br:=(v7 hA hinj hbA haA hba).1 r (c (mf.mp hr).1);have hc:=csa (k r hr);rw[hHc,h1] at hc;have s:=(mf.mp (mf.mp hr).1).2;dsimp only;omega)).2
    norm_num;linarith
  · dsimp[Lj];rw[if_neg h1]
    have t:2≤ j:=by omega
    have o:=vQ hM sds hA hinj m.2.1 m.2.2
    have u: ∑ g∈Fprop.image (fun r=>(r.1,r.2\H)),z4 g≤1 / 4:=by
     calc _≤ ∑ g∈Fprop.image (fun r=>(r.1,r.2\H)),(1 / 4:ℚ)*z5 g:=
           sum_le_sum fun g hg=>by
             rw[z7];rcases mi.mp hg with ⟨r,hr,rfl⟩;have hl:=(v7 hA hinj hbA haA hba).1 r (c (mf.mp hr).1) |>.2.2.2.2.1;have hc:=csa (k r hr);rw[hHc] at hc
             have hbr:=zc t (by omega:j≤#r.1)
             have hrc:0≤ z5 (r.1,r.2\H):=by unfold z5;positivity
             dsimp only;rw[show #(r.2\H)=#r.1 - j by omega];nlinarith
       _ = (1 / 4:ℚ)* ∑ g∈Fprop.image (fun r=>(r.1,r.2\H)),z5 g:=(mul_sum _ _ _).symm
       _≤1 / 4:=by linarith
    calc (1 / (2:ℚ)^j)* ∑ g∈Fprop.image (fun r=>(r.1,r.2\H)),z4 g
        ≤(1 / (2:ℚ)^j)*(1 / 4):=mul_le_mul_of_nonneg_left u (by positivity)
      _ = 1 / (2:ℚ)^(j+2):=by rw[pow_add];norm_num;ring
 have v:∀ r∈Fend,r.1⊆A∧r.2⊆A∧Disjoint r.1 r.2:=fun r hr=>by
  have b_:=(v7 hA hinj hbA haA hba).1 r (c (mf.mp hr).1);exact ⟨b_.1,b_.2.1,b_.2.2.1⟩
 have w:z3 Fend:=fun r1 h1 r2 h2 hne=>
  d r1 (c (mf.mp h1).1) r2 (c (mf.mp h2).1) hne
 have y:=za v w (S:={a}) fun r hr=>
  Finset.disjoint_singleton_right.mpr (vg hA hbA haA hba (c (mf.mp hr).1)).2
 have z:=w2 hM sds hA hinj y.2.1 y.2.2
  (δ:=2*(a - b)+a)
  (fun g hg=>by
   rcases mi.mp hg with ⟨r,hr,rfl⟩;have hd:=(v7 hA hinj hbA haA hba).1 r (c (mf.mp hr).1) |>.2.2.2.1;have hs:=sum_sdiff (singleton_subset_iff.mpr (mf.mp hr).2) (f:=id);dsimp[id] at hs ⊢;rw[ssn] at hs;linear_combination hd - hs)
  (fun g hg=>by
   rcases mi.mp hg with ⟨r,hr,rfl⟩;have br:=(v7 hA hinj hbA haA hba).1 r (c (mf.mp hr).1);have hc:=csa (singleton_subset_iff.mpr (mf.mp hr).2);rw[card_singleton] at hc;have s:=(mf.mp (mf.mp hr).1).2;dsimp only;omega)
 have ha: ∑ r∈Fend,(1:ℚ) / (4:ℚ)^#r.1≤9 / 64:=by
  have q: ∑ r∈Fend,(1:ℚ) / (4:ℚ)^#r.1=
   (1 / 2:ℚ)* ∑ g∈Fend.image (fun r=>(r.1,r.2\{a})),z4 g:=by
   rw[sum_image y.1,mul_sum];refine sum_congr rfl fun r hr=>?_;have hl:=(v7 hA hinj hbA haA hba).1 r (c (mf.mp hr).1) |>.2.2.2.2.1;have hc:=csa (singleton_subset_iff.mpr (mf.mp hr).2);rw[card_singleton] at hc;unfold z4;dsimp only
   have hp:(4:ℚ)^#r.1=(2:ℚ)^(2*#r.1):=by rw[show (4:ℚ)=2^2 by norm_num,← pow_mul]
   rw[hp,show 2*#r.1=1+(#r.1+#(r.2\{a})) by omega,pow_add];field_simp
  rw[q];linarith [z.2]
 have hb:#(Fend.filter fun r=>#r.1=2)≤2:=by
  refine le_trans ?_ z.1;refine card_le_card_of_injOn (fun r=>(r.1,r.2\{a}))
   (fun r hr=>by
    rcases mf.mp hr with ⟨hrE,hc2⟩;have hl:=(v7 hA hinj hbA haA hba).1 r (c (mf.mp hrE).1) |>.2.2.2.2.1;have hc:=csa (singleton_subset_iff.mpr (mf.mp hrE).2);rw[card_singleton] at hc
    exact mf.mpr ⟨mi2 _ hrE,hc2,by dsimp only;omega⟩)
   (fun r1 h1 r2 h2 heq=>y.1 (mf.mp h1).1 (mf.mp h2).1 heq)
 exact ⟨n,p,ha,hb⟩
lemma wC {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) :
 let O01:=A.offDiag.filter fun p=>mT A p.1 p.2=0∧pJ A p.1 p.2=1∧(oA A p.1 p.2).Nonempty
 let O11:=A.offDiag.filter fun p=>mT A p.1 p.2=1∧pJ A p.1 p.2=1∧(oA A p.1 p.2).Nonempty
 let OX2:=O01.filter fun p=>∃ r∈hX A p.1 p.2,#r.1=2
 2*#OX2≤#O01+#O11+2:=by
 intro O01 O11 OX2;have d:∀ p∈O01∪O11,
  ∃ u c:ZMod M,u∈A∧c∈A∧oA A p.1 p.2={u}∧
   c≠ p.1∧c≠ p.2∧c≠ u∧u≠ p.1∧u≠ p.2∧2*p.1+u=2*c+p.2:=by
  intro ⟨b,a⟩ hp
  have ⟨o,hHne,hj1⟩:(b,a)∈A.offDiag∧(oA A b a).Nonempty∧pJ A b a=1:=by
   rcases mu.mp hp with h | h <;>
    (rcases mf.mp h with ⟨hm,_,hj,hn⟩;exact ⟨hm,hn,hj⟩)
  have e:#(oA A b a)=1:=by
   unfold pJ at hj1;by_cases hco:(oA A b a).Nonempty∧(oA A a b).Nonempty
   · rw[if_pos hco] at hj1;omega
   · rw[if_neg hco] at hj1;have g:oA A a b=∅:=nne2.mp fun h2=>hco ⟨hHne,h2⟩;rw[g,card_empty] at hj1;omega
  rcases ce1.mp e with ⟨u,hu⟩
  have j:u∈oA A b a:=by rw[hu];simp
  rcases mf.mp j with ⟨huA,hub,hua,c,hcA,hcb,hca,hcu,q⟩;exact ⟨u,c,huA,hcA,hu,hcb,hca,hcu,hub,hua,q⟩
 let par:ZMod M×ZMod M→ Finset (ZMod M):=fun p=>
  if h:p∈O01∪O11 then {p.1,Classical.choose (ccs (d p h))} else ∅
 have l:∀ p (hp:p∈O01∪O11),
  ∃ u c:ZMod M,u∈A∧c∈A∧oA A p.1 p.2={u}∧
   c≠ p.1∧c≠ p.2∧c≠ u∧u≠ p.1∧u≠ p.2∧
   2*p.1+u=2*c+p.2∧par p={p.1,c}:=by
  intro p hp
  let h1:=ccs (d p hp)
  exact ⟨Classical.choose (d p hp),Classical.choose h1,
   (ccs h1).1,(ccs h1).2.1,
   (ccs h1).2.2.1,(ccs h1).2.2.2.1,
   (ccs h1).2.2.2.2.1,(ccs h1).2.2.2.2.2.1,
   (ccs h1).2.2.2.2.2.2.1,(ccs h1).2.2.2.2.2.2.2.1,
   (ccs h1).2.2.2.2.2.2.2.2,by dsimp[par];rw[dif_pos hp]⟩
 have n:∀ {b c u1 a1 u2 a2:ZMod M},
  b∈A→ c∈A→ b≠ c→
  u1∈A→ a1∈A→ u1≠ a1→2*b+u1=2*c+a1→
  u2∈A→ a2∈A→ u2≠ a2→2*b+u2=2*c+a2→
  u1=u2∧a1=a2:=by
  intro b c u1 a1 u2 a2 hbA hcA hbc hu1 ha1 hne1 he1 hu2 ha2 hne2 he2;have o:∀ u a:ZMod M,u∈A→ a∈A→ u≠ a→2*b+u=2*c+a→
   (({u},{a}):SRow (ZMod M))∈mE A b c:=fun u a hu ha hne he=>
   mf.mpr ⟨mf.mpr
    ⟨mem_product.mpr ⟨mpw.mpr (singleton_subset_iff.mpr hu),
     mpw.mpr (singleton_subset_iff.mpr ha)⟩,
     disjoint_singleton.mpr hne,singleton_nonempty u,by simp,by simpa using he⟩,
    by simp⟩
  have q:=card_le_one.mp (v7 hA hinj hbA hcA hbc).2.2
   _ (o u1 a1 hu1 ha1 hne1 he1) _ (o u2 a2 hu2 ha2 hne2 he2)
  exact ⟨singleton_injective (congrArg Prod.fst q),singleton_injective (congrArg Prod.snd q)⟩
 have s:∀ {b a:ZMod M},(b,a)∈O01→
  ∃ u v c:ZMod M,u∈A∧v∈A∧c∈A∧
   u≠ b∧u≠ a∧v≠ b∧v≠ a∧u≠ v∧
   c≠ b∧c≠ a∧c≠ u∧
   2*b+v=2*a+u∧2*b+u=2*c+a∧2*c+v=2*u+a∧
   oA A b a={u}∧par (b,a)={b,c}∧
   (c,u)∈O01∪O11∧par (c,u)={b,c}:=by
  intro b a hba_mem;have ⟨hodd,hm0,hj1,hHne⟩:=mf.mp hba_mem;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have t:(b,a)∈O01∪O11:=mem_union_left _ hba_mem;rcases l (b,a) t with ⟨u,c,huA,hcA,hHu,hcb,hca,hcu,hub,hua,hhelp,hpar_ba⟩;rcases vN hA hinj hbA haA hba hm0 with ⟨u0,v,hu0A,hvA,_,_,hvb,hva,hu0v,hsum_m,hHu0,_,_,_,_,_,_,_⟩;have hb:u=u0:=ms.mp (hHu0 (hHu ▸ ms2 u));subst hb;dsimp only at hbA haA hba hHu hcb hca hcu hub hua hhelp hpar_ba hvb hva hsum_m hHu0
  have hc:2*c+v=2*u+a:=by linear_combination hsum_m - hhelp
  have hd:(c,u)∈A.offDiag:=mo.mpr ⟨hcA,huA,hcu⟩;have hf:a∈oA A c u:=mf.mpr
   ⟨haA,hca.symm,hua.symm,b,hbA,hcb.symm,hub.symm,hba,by linear_combination -hhelp⟩
  have hg:(({v},{a}):SRow (ZMod M))∈mE A c u:=
   mf.mpr ⟨mf.mpr
    ⟨mem_product.mpr ⟨mpw.mpr (singleton_subset_iff.mpr hvA),
     mpw.mpr (singleton_subset_iff.mpr haA)⟩,
     disjoint_singleton.mpr hva,singleton_nonempty v,by simp,by simpa using hc⟩,
    by simp⟩
  have hh:mT A c u=(eT c u ({v},{a}):ℤ):=by
   unfold mT;have hi:(mE A c u).Nonempty:=⟨_,hg⟩;rw[dif_pos hi]
   have:=card_le_one.mp (v7 hA hinj hcA huA hcu).2.2 _ (ccs hi) _ hg
   rw[this]
  have hl:eT c u ({v},{a})=if v=c then 1 else 0:=by
   unfold eT;simp only[ms];by_cases hvc:v=c
   · simp[hvc,hua]
   · simp[hvc,Ne.symm hvc,hua]
  have ho:oA A c u={a}:=by
   refine eq_singleton_iff_unique_mem.mpr ⟨hf,fun w hw=>?_⟩;have hE1:=(vm hA hcA huA hcu (mf.mp hg).1).1;rcases hE1 with j | hat
   · exact absurd (ms.mp j) hua
   · exact ms.mp (hat hw)
  have hs:oA A u c=∅:=by
   refine eq_empty_iff_forall_notMem.mpr fun w hw=>?_;rcases mf.mp hw with ⟨hwA,hwu,hwc,c',hc'A,hc'u,hc'c,hc'w,heq_c' ⟩
   have ht:w≠ a:=fun h=>by
    rw[h] at hw heq_c';by_cases hvc:v=c
    · have hv:3*c=2*u+a:=by rw[hvc] at hc;linear_combination hc
      exact hc'c (hinj hc'A hcA (by linear_combination -heq_c' - hv))
    · have hy:(({a},{v}):SRow (ZMod M))∈fE A u c:=
       mf.mpr ⟨mem_product.mpr ⟨mpw.mpr (singleton_subset_iff.mpr haA),
        mpw.mpr (singleton_subset_iff.mpr hvA)⟩,
        disjoint_singleton.mpr hva.symm,singleton_nonempty a,by simp,by simpa using hc.symm⟩
      rcases (vm hA huA hcA hcu.symm hy).1 with hc_in | hat
      · exact hvc (ms.mp hc_in).symm
      · exact hva (ms.mp (hat hw)).symm
   let S:Finset (ZMod M):={a,c,u,w}
   have hSA:S⊆A:=fun x hx=>by
    simp only[S,mn,ms] at hx;rcases hx with rfl | rfl | rfl | rfl <;> assumption
   have hab:#S=4:=by
    rw[cin (by simp[hca.symm,hua.symm,ht.symm]),
     cin (by simp[hcu,hwc.symm]),
     cin (by simp[hwu.symm]),card_singleton]
   let m:ZMod M→ℕ:=fun z=>(if z∈A\S then 1 else 0)+(if z=b then 2 else 0)+(if z=c' then 2 else 0)
   have hmc: ∑ z∈A,m z=#A:=by
    have h1: ∑ z∈A,(if z∈A\S then 1 else 0)=#(A\S):=by
     rw[sbl,Nat.cast_id];congr 1;ext z;simp only[mf,msd];exact ⟨fun h=>h.2,fun h=>⟨h.1,h⟩⟩
    have had:=card_sdiff_of_subset hSA;have hle4:4≤#A:=hab ▸ clc hSA
    rw[show ∑ z∈A,m z=(∑ z∈A,(if z∈A\S then 1 else 0))+(∑ z∈A,if z=b then 2 else 0)+(∑ z∈A,if z=c' then 2 else 0) by
     simp only[m,sad]]
    rw[h1,had,hab,show ∑ z∈A,(if z=b then 2 else 0)=2 by simp[hbA],
     show ∑ z∈A,(if z=c' then 2 else 0)=2 by simp[hc'A]];omega
   have hms: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈A,z:=by
    have hrw: ∑ z∈A,(m z:ZMod M)*z=
     (∑ z∈A,if z∈A\S then z else 0)+(∑ z∈A,if z=b then 2*z else 0)+(∑ z∈A,if z=c' then 2*z else 0):=by
     rw[← sad,← sad]
     exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
    have hsd: ∑ z∈A,(if z∈A\S then z else 0)= ∑ z∈A\S,z:=by
     rw[← sum_filter];congr 1;ext z;simp only[mf,msd];exact ⟨fun h=>h.2,fun h=>⟨h.1,h⟩⟩
    have hai: ∑ z∈S,z=a+c+u+w:=by
     dsimp[S]
     rw[sum_insert (by simp[hca.symm,hua.symm,ht.symm]),
      sum_insert (by simp[hcu,hwc.symm]),
      sum_insert (by simp[hwu.symm]),ssn];ring
    have haj:=sum_sdiff hSA (f:=id);dsimp[id] at haj
    rw[hrw,hsd,show ∑ z∈A,(if z=b then 2*z else 0)=2*b by simp[hbA],
     show ∑ z∈A,(if z=c' then 2*z else 0)=2*c' by simp[hc'A]]
    linear_combination haj - hai+hhelp - heq_c'
   have hak:=hA m hmc hms a haA
   have ha_n:a∉A\S:=fun h=>(msd.mp h).2 (by simp[S])
   dsimp[m] at hak;rw[if_neg ha_n,if_neg hba.symm] at hak;split_ifs at hak <;> omega
  have ham:pJ A c u=1:=by
   unfold pJ;rw[if_neg (fun h=>not_nonempty_empty (hs ▸ h.2)),ho,hs];simp
  have han:(c,u)∈O01∪O11:=by
   rw[hl] at hh;by_cases hvc:v=c
   · rw[if_pos hvc] at hh;exact mem_union_right _ (mf.mpr ⟨hd,hh,ham,ho ▸ singleton_nonempty a⟩)
   · rw[if_neg hvc] at hh;exact mem_union_left _ (mf.mpr ⟨hd,hh,ham,ho ▸ singleton_nonempty a⟩)
  have hao:par (c,u)={b,c}:=by
   rcases l (c,u) han with ⟨u',c',_,hc'A,hH',_,_,_,_,_,hhelp',hpar' ⟩;dsimp only at hH' hhelp' hpar'
   have hap:u' =a:=ms.mp (show u' ∈{a} by rw[← ho,hH'];simp)
   rw[hap] at hhelp'
   have haq:c' =b:=hinj hc'A hbA (by linear_combination -hhelp' - hhelp)
   rw[hpar',haq,pair_comm]
  exact ⟨u,v,c,huA,hvA,hcA,hub,hua,hvb,hva,hu0v,hcb,hca,hcu,hsum_m,hhelp,hc,hHu,hpar_ba,han,hao⟩
 let T:=OX2.image par
 have hT_twice:2*#T≤#(O01∪O11):=by
  have har:2*#T≤ ∑ S∈T,#((O01∪O11).filter fun p=>par p=S):=by
   calc 2*#T= ∑ _S∈T,2:=by rw[sct,smul_eq_mul,mul_comm]
     _≤ _:=sum_le_sum fun S hS=>by
       rcases mi.mp hS with ⟨⟨b,a⟩,hpX,rfl⟩;have has:=(mf.mp hpX).1;rcases s has with ⟨u,_,c,_,_,_,_,_,_,_,_,hcb,_,_,_,_,_,_,hpar_ba,hcu_in,hao⟩
       have hat:({(b,a),(c,u)}:Finset (ZMod M×ZMod M))⊆(O01∪O11).filter (fun p=>par p=par (b,a)):=by
         intro x hx;simp only[mn,ms] at hx;rcases hx with rfl | rfl
         · exact mf.mpr ⟨mem_union_left _ has,rfl⟩
         · exact mf.mpr ⟨hcu_in,hao.trans hpar_ba.symm⟩
       have hau:(b,a)≠(c,u):=fun h=>hcb (congrArg Prod.fst h).symm
       calc 2=#({(b,a),(c,u)}:Finset (ZMod M×ZMod M)):=(card_pair hau).symm
         _≤ _:=clc hat
  have hav: ∑ S∈T,#((O01∪O11).filter fun p=>par p=S)≤#(O01∪O11):=by
   rw[← card_biUnion (fun S1 _ S2 _ hne=>dl.mpr fun p h1 h2=>
    hne ((mf.mp h1).2.symm.trans (mf.mp h2).2))]
   exact clc (biUnion_subset.mpr fun _ _ => fsu _ _)
  exact har.trans hav
 have haw:Disjoint O01 O11:=dl.mpr fun p h1 h2=>by
  have m1:=(mf.mp h1).2.1;have m2:=(mf.mp h2).2.1;omega
 have hO_card:#(O01∪O11)=#O01+#O11:=cud haw
 let T2:=T.filter fun S=>2≤#(OX2.filter fun p=>par p=S)
 have hax:∀ S∈T,#(OX2.filter fun p=>par p=S)≤2:=by
  intro S hS;rcases mi.mp hS with ⟨⟨b,a⟩,hpX,rfl⟩;have has:=(mf.mp hpX).1;rcases s has with ⟨u,_,c,huA,_,hcA,hub,hua,_,_,_,hcb,hca,hcu,_,hhelp,_,_,hpar_ba,_,_⟩;have ⟨hbA,haA,_⟩:=mo.mp (mf.mp has).1
  have hat:OX2.filter (fun p=>par p=par (b,a))⊆{(b,a),(c,u)}:=by
   intro ⟨b',a' ⟩ hp';have ⟨hpX',hpar' ⟩:=mf.mp hp';have hay:=(mf.mp hpX').1;rcases s hay with ⟨u',_,c',hu'A,_,hc'A,hub',hua',_,_,_,hcb',hca',hcu',_,hhelp',_,_,hpar_ba',_,_⟩;have ⟨hb'A,ha'A,_⟩:=mo.mp (mf.mp hay).1;have haz:({b',c'}:Finset (ZMod M))={b,c}:=hpar_ba'.symm.trans (hpar'.trans hpar_ba);have hbb:b' ∈({b,c}:Finset (ZMod M)):=haz ▸ mem_insert_self b' {c'};have hbd:c' ∈({b,c}:Finset (ZMod M)):=haz ▸ mem_insert_of_mem (ms2 c');simp only[mn,ms] at hbb hbd ⊢;rcases hbb with rfl | rfl
   · have hbe:c' =c:=hbd.resolve_left hcb';subst hbe;have ⟨_,haeq⟩:=n hbA hcA hcb.symm hu'A ha'A (fun h=>hua' (h ▸ rfl)) hhelp' huA haA hua hhelp
     left;exact Prod.ext rfl haeq
   · have hbe:c' =b:=hbd.resolve_right hcb';subst hbe
     have ⟨haeq,_⟩:=n hbA hcA hcb.symm ha'A hu'A (fun h=>hua' h.symm) (by linear_combination -hhelp') huA haA hua hhelp
     right;exact Prod.ext rfl haeq
  exact (clc hat).trans (Finset.card_le_two)
 have hT2_le1:#T2≤1:=by
  rcases wl (M:=M) with ⟨k,hk⟩
  have hbf:T2⊆(A.offDiag.filter fun p=>p.1 - p.2=k).image (fun p=>({p.1,p.2}:Finset (ZMod M))):=by
   intro S hS;have ⟨hST,hge2⟩:=mf.mp hS;rcases mi.mp hST with ⟨⟨b,a⟩,hpX,rfl⟩;have has:=(mf.mp hpX).1;rcases s has with ⟨u,v,c,huA,hvA,hcA,hub,hua,hvb,hva,huv,hcb,hca,hcu,hsum_m,hhelp,hc,hHu,hpar_ba,_,hao⟩;have ⟨hbA,haA,hba⟩:=mo.mp (mf.mp has).1;have hau:(b,a)≠(c,u):=fun h=>hcb (congrArg Prod.fst h).symm
   have hbg:OX2.filter (fun p=>par p=par (b,a))⊆{(b,a),(c,u)}:=by
    intro ⟨b',a' ⟩ hp';have ⟨hpX',hpar' ⟩:=mf.mp hp';have hay:=(mf.mp hpX').1;rcases s hay with ⟨u',_,c',hu'A,_,hc'A,_,hua',_,_,_,hcb',_,_,_,hhelp',_,_,hpar_ba',_,_⟩;have haz:({b',c'}:Finset (ZMod M))={b,c}:=hpar_ba'.symm.trans (hpar'.trans hpar_ba);have hbb:b' ∈({b,c}:Finset (ZMod M)):=haz ▸ mem_insert_self b' {c'};have hbd:c' ∈({b,c}:Finset (ZMod M)):=haz ▸ mem_insert_of_mem (ms2 c');simp only[mn,ms] at hbb hbd ⊢;rcases hbb with rfl | rfl
    · have hbe:c' =c:=hbd.resolve_left hcb';subst hbe;have ⟨_,haeq⟩:=n hbA hcA hcb.symm hu'A (mo.mp (mf.mp hay).1).2.1
       (fun h=>hua' (h ▸ rfl)) hhelp' huA haA hua hhelp
      left;exact Prod.ext rfl haeq
    · have hbe:c' =b:=hbd.resolve_right hcb';subst hbe;have ⟨haeq,_⟩:=n hbA hcA hcb.symm (mo.mp (mf.mp hay).1).2.1 hu'A
       (fun h=>hua' h.symm) (by linear_combination -hhelp') huA haA hua hhelp
      right;exact Prod.ext rfl haeq
   have hbh:OX2.filter (fun p=>par p=par (b,a))={(b,a),(c,u)}:=
    eq_of_subset_of_card_le hbg (by rw[card_pair hau];exact hge2)
   have hbi:(c,u)∈OX2:=(mf.mp (show (c,u)∈OX2.filter (fun p=>par p=par (b,a)) by rw[hbh];simp)).1
   have hbj:∀ {b0 a0 u0 v0:ZMod M},b0∈A→ a0∈A→ b0≠ a0→
    mT A b0 a0=0→ oA A b0 a0={u0}→ u0∈A→ v0∈A→
    u0≠ b0→ u0≠ a0→ v0≠ b0→ v0≠ a0→ u0≠ v0→
    2*b0+v0=2*a0+u0→(∃ r∈hX A b0 a0,#r.1=2)→
    ∃ x∈A,x≠ a0∧x≠ u0∧x≠ v0∧2*u0+x=2*v0+a0:=by
    intro b0 a0 u0 v0 hb0 ha0 g hm0' hH0 hu0 hv0 hu0b hu0a hv0b hv0a hu0v0 hsm0 ⟨r,hr,hrc2⟩;rcases vN hA hinj hb0 ha0 g hm0' with ⟨u1,v1,hu1A,hv1A,_,_,_,_,hu1v1,hsm1,hHu1,hmem0,_,_,_,_,_,_⟩;have hbk:u0=u1:=ms.mp (hHu1 (hH0 ▸ ms2 u0));subst hbk;have hbl:v0=v1:=(n hb0 ha0 g hv0 hu0 hu0v0.symm hsm0 hv1A hu0 hu1v1.symm hsm1).1;subst hbl;have mr:=hmem0 r hr;have ⟨hrF,_⟩:=mf.mp hr;have br:=(v7 hA hinj hb0 ha0 g).1 r hrF
    have hbm:a0∈r.2:=by
     rcases (vm hA hb0 ha0 g hrF).1 with h | hat
     · exact h
     · exact absurd (hat (hH0 ▸ ms2 u0)) mr.2.2.1
    have hce:#(r.1.erase u0)=1:=by rw[cem mr.1,hrc2]
    rcases ce1.mp hce with ⟨x,hx⟩;have hx1:x∈r.1:=qme (hx ▸ ms2 x);have hxu:x≠ u0:=(me.mp (hx ▸ ms2 x)).1;have hxa:x≠ a0:=fun h=>(vg hA hb0 ha0 g hrF).2 (h ▸ hx1);have hxv:x≠ v0:=fun h=>dl.mp br.2.2.1 hx1 (h ▸ mr.2.1);have hbs:r.2={v0,a0}:=(eq_of_subset_of_card_le
     (fun z hz=>by simp only[mn,ms] at hz;rcases hz with rfl | rfl;exact mr.2.1;exact hbm)
     (by rw[card_pair hv0a,← br.2.2.2.2.1,hrc2])).symm
    have s1:=as2 r.1 id mr.1;dsimp[id] at s1;rw[hx,ssn] at s1
    have s2: ∑ z∈r.2,z=v0+a0:=by rw[hbs,sum_pair hv0a]
    exact ⟨x,br.1 hx1,hxa,hxu,hxv,by linear_combination br.2.2.2.1+s1+s2 - hsm0⟩
   have hm0:mT A b a=0:=(mf.mp has).2.1;rcases hbj hbA haA hba hm0 hHu huA hvA hub hua hvb hva huv hsum_m (mf.mp hpX).2 with
    ⟨x,hxA,hxa,hxu,hxv,hx_eq⟩
   have hbu:=(mf.mp hbi).1;rcases s hbu with ⟨a1,v1,b1,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hHcu1,_,_,_⟩;have hh:=(mf.mp hbu).2.1
   have hbv:oA A c u={a}:=by
    have hbm:a∈oA A c u:=mf.mpr
     ⟨haA,hca.symm,hua.symm,b,hbA,hcb.symm,hub.symm,hba,by linear_combination -hhelp⟩
    have:a=a1:=ms.mp (hHcu1 ▸ hbm)
    rwa [this]
   rcases hbj hcA huA hcu hh hbv haA hvA hca.symm hua.symm (fun h=>by
    have hmt1:mT A c u=1:=by
     unfold mT;have hbx:(({v},{a}):SRow (ZMod M))∈mE A c u:=mf.mpr
      ⟨mf.mpr ⟨mem_product.mpr ⟨mpw.mpr (singleton_subset_iff.mpr hvA),
       mpw.mpr (singleton_subset_iff.mpr haA)⟩,
       disjoint_singleton.mpr hva,singleton_nonempty v,by simp,by simpa using hc⟩,by simp⟩
     rw[dif_pos ⟨_,hbx⟩];rw[card_le_one.mp (v7 hA hinj hcA huA hcu).2.2 _ (ccs ⟨_,hbx⟩) _ hbx];unfold eT;simp[h,hua]
    exact absurd (hmt1.symm.trans hh) (by norm_num)) huv.symm hva.symm hc (mf.mp hbi).2 with
    ⟨y,hyA,hyu,hya,hyv,hy_eq⟩
   have hxy:x=y:=by
    by_contra hne_xy
    let S4:Finset (ZMod M):={a,u,x,y}
    have hbz:S4⊆A:=fun z hz=>by
     simp only[S4,mn,ms] at hz;rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hcc:#S4=4:=by
     rw[cin (by simp[hua.symm,hxa.symm,hya.symm]),
      cin (by simp[hxu.symm,hyu.symm]),
      cin (by simp[hne_xy]),card_singleton]
    let m:ZMod M→ℕ:=fun z=>(if z∈A\S4 then 1 else 0)+(if z=v then 4 else 0)
    have hmc: ∑ z∈A,m z=#A:=by
     have h1: ∑ z∈A,(if z∈A\S4 then 1 else 0)=#(A\S4):=by
      rw[sbl,Nat.cast_id];congr 1;ext z;simp only[mf,msd];exact ⟨fun h=>h.2,fun h=>⟨h.1,h⟩⟩
     have hle4:4≤#A:=hcc ▸ clc hbz
     rw[show ∑ z∈A,m z=(∑ z∈A,if z∈A\S4 then 1 else 0)+(∑ z∈A,if z=v then 4 else 0) by simp only[m,sad]]
     rw[h1,card_sdiff_of_subset hbz,hcc,show ∑ z∈A,(if z=v then 4 else 0)=4 by simp[hvA]];omega
    have hms: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈A,z:=by
     have hrw: ∑ z∈A,(m z:ZMod M)*z=(∑ z∈A,if z∈A\S4 then z else 0)+(∑ z∈A,if z=v then 4*z else 0):=by
      rw[← sad];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
     have hsd: ∑ z∈A,(if z∈A\S4 then z else 0)= ∑ z∈A\S4,z:=by
      rw[← sum_filter];congr 1;ext z;simp only[mf,msd];exact ⟨fun h=>h.2,fun h=>⟨h.1,h⟩⟩
     have hS4s: ∑ z∈S4,z=a+u+x+y:=by
      dsimp[S4]
      rw[sum_insert (by simp[hua.symm,hxa.symm,hya.symm]),
       sum_insert (by simp[hxu.symm,hyu.symm]),
       sum_insert (by simp[hne_xy]),ssn];ring
     have haj:=sum_sdiff hbz (f:=id);dsimp[id] at haj
     rw[hrw,hsd,show ∑ z∈A,(if z=v then 4*z else 0)=4*v by simp[hvA]];dsimp only at hx_eq
     linear_combination haj - hS4s - hx_eq - hy_eq
    have hmv:=hA m hmc hms v hvA
    have hcg:v∈A\S4:=msd.mpr ⟨hvA,by simp[S4,hva,huv.symm,hxv.symm,hyv.symm]⟩
    dsimp[m] at hmv;rw[if_pos hcg,if_pos rfl] at hmv;omega
   have h3ua:3*(u - a)=0:=by rw[← hxy] at hy_eq;linear_combination hx_eq - hy_eq
   have h6cb:6*(c - b)=0:=by linear_combination h3ua - 3*hhelp
   have h2cb:2*(c - b)≠0:=fun h=>hcb (hinj hcA hbA (by linear_combination h))
   have h3cb:3*(c - b)≠0:=fun h=>by
    have hcl:(({b},{c}):SRow (ZMod M))∈mE A b c:=mf.mpr
     ⟨mf.mpr ⟨mem_product.mpr ⟨mpw.mpr (singleton_subset_iff.mpr hbA),
      mpw.mpr (singleton_subset_iff.mpr hcA)⟩,
      disjoint_singleton.mpr hcb.symm,singleton_nonempty b,by simp,by simpa using (by linear_combination -h:2*b+b=2*c+c)⟩,by simp⟩
    have hcm:(({u},{a}):SRow (ZMod M))∈mE A b c:=mf.mpr
     ⟨mf.mpr ⟨mem_product.mpr ⟨mpw.mpr (singleton_subset_iff.mpr huA),
      mpw.mpr (singleton_subset_iff.mpr haA)⟩,
      disjoint_singleton.mpr hua,singleton_nonempty u,by simp,by simpa using hhelp⟩,by simp⟩
    exact hub (singleton_injective (congrArg Prod.fst (card_le_one.mp (v7 hA hinj hbA hcA hcb.symm).2.2 _ hcm _ hcl)))
   rcases hk (c - b) h6cb h2cb h3cb with hpos | hneg
   · exact mi.mpr ⟨(c,b),mf.mpr ⟨mo.mpr ⟨hcA,hbA,hcb⟩,hpos⟩,
      by rw[hpar_ba,pair_comm]⟩
   · exact mi.mpr ⟨(b,c),mf.mpr ⟨mo.mpr ⟨hbA,hcA,hcb.symm⟩,by linear_combination -hneg⟩,
      hpar_ba.symm⟩
  exact (clc hbf).trans (Finset.card_image_le.trans (w0 hA hinj k))
 have hcn:#OX2= ∑ S∈T,#(OX2.filter fun p=>par p=S):=by
  have har:OX2=T.biUnion fun S=>OX2.filter fun p=>par p=S:=by
   ext p;simp only[mem_biUnion,mf,T,mi];exact ⟨fun hp=>⟨par p,⟨p,hp,rfl⟩,hp,rfl⟩,fun ⟨_,_,hp,_⟩=>hp⟩
  conv_lhs=>rw[har]
  rw[card_biUnion (fun S1 _ S2 _ hne=>dl.mpr fun p h1 h2=>
   hne ((mf.mp h1).2.symm.trans (mf.mp h2).2))]
 have hOX2_le:#OX2≤#T+#T2:=by
  rw[hcn]
  calc ∑ S∈T,#(OX2.filter fun p=>par p=S)
      ≤ ∑ S∈T,(1+if 2≤#(OX2.filter fun p=>par p=S) then 1 else 0):=
        sum_le_sum fun S hS=>by
          have:=hax S hS;split_ifs <;> omega
    _ = #T+#T2:=by
        rw[sad,sct,smul_eq_mul,mul_one,sbl,Nat.cast_id]
 omega
def IsWordOf {M:ℕ} (A:Finset (ZMod M)) (s:ℕ) (m:ZMod M→ℕ):Prop:=
 (∀ x,x∉A→ m x=0)∧ ∑ x∈A,m x=s
def wordSum {M:ℕ} (A:Finset (ZMod M)) (m:ZMod M→ℕ):ZMod M:=
 ∑ x∈A,(m x:ZMod M)*x
noncomputable def vd {M:ℕ} [NeZero M] (A:Finset (ZMod M)) (s:ℕ):Finset (ZMod M):=
 (univ:Finset (ZMod M)).filter fun z=>∃ m,IsWordOf A s m∧wordSum A m=z
noncomputable def lK {M:ℕ} [NeZero M] (A:Finset (ZMod M)) (s:ℕ):Finset (ZMod M):=
 (univ:Finset (ZMod M)).filter fun z=>∃ m,IsWordOf A s m∧(∃ b∈A,2≤ m b)∧wordSum A m=z
def vv {M:ℕ} (A:Finset (ZMod M)) (s:ℕ):Finset (ZMod M):=
 (A.powersetCard s).image fun W=> ∑ x∈W,x
noncomputable def pL {M:ℕ} (A:Finset (ZMod M)) (s:ℕ) (z:ZMod M):Finset (ZMod M):=
 A.filter fun b=>∃ V∈(A.erase b).powersetCard (s - 2),2*b+ ∑ x∈V,x=z
noncomputable def tL {M:ℕ} (A:Finset (ZMod M)) (s:ℕ) (z:ZMod M):Finset (ZMod M):=
 A.filter fun b=>∃ V∈A.powersetCard (s - 2),b∈V∧2*b+ ∑ x∈V,x=z
def v8 {M:ℕ} (A:Finset (ZMod M)) (a:ZMod M) (s:ℕ) (z:ZMod M):Prop:=
 ∃ m,IsWordOf A s m∧1≤ m a∧wordSum A m=z
def ve {M:ℕ} (W:Finset (ZMod M)):ZMod M→ℕ:=fun x=>if x∈W then 1 else 0
def vi {M:ℕ} (m:ZMod M→ℕ) (a:ZMod M):ZMod M→ℕ:=
 fun x=>if x=a then m x - 1 else m x
def vf {M:ℕ} (m:ZMod M→ℕ) (a:ZMod M):ZMod M→ℕ:=
 fun x=>if x=a then m x+1 else m x
lemma vF {M:ℕ} {A W:Finset (ZMod M)} (hWA:W⊆A) :
 IsWordOf A #W (ve W):=
 ⟨fun x hx=>if_neg (fun h=>hx (hWA h)),by
  unfold ve;rw[sbl,Nat.cast_id];congr 1;ext x;simp only[mf,ari];exact fun h=>hWA h⟩
lemma vG {M:ℕ} {A W:Finset (ZMod M)} (hWA:W⊆A) :
 wordSum A (ve W)= ∑ x∈W,x:=by
 unfold wordSum ve
 calc ∑ x∈A,((if x∈W then 1 else 0:ℕ):ZMod M)*x
     = ∑ x∈A,if x∈W then x else 0:=sum_congr rfl fun x _ => by split_ifs <;> simp
   _ = ∑ x∈A.filter (·∈W),x:=(sum_filter _ _).symm
   _ = ∑ x∈W,x:=by congr 1;ext x;simp only[mf,ari];exact fun h=>hWA h
lemma vV {M:ℕ} {A:Finset (ZMod M)} {s:ℕ} {m:ZMod M→ℕ} {a:ZMod M}
 (hm:IsWordOf A s m) (ha:a∈A) (h1:1≤ m a) :
 IsWordOf A (s - 1) (vi m a):=
 ⟨fun x hx=>by unfold vi;split_ifs with h;exact absurd (h ▸ ha) hx;exact hm.1 x hx,by
  have b:=as2 A (vi m a) ha;have c:=as2 A m ha;have d: ∑ x∈A.erase a,vi m a x= ∑ x∈A.erase a,m x:=
   sum_congr rfl fun x hx=>if_neg (ne_of_mem_erase hx)
  have e:vi m a a=m a - 1:=if_pos rfl;have f:=hm.2;rw[← b,e,d];rw[← c] at f;omega⟩
lemma vS {M:ℕ} {A:Finset (ZMod M)} {m:ZMod M→ℕ} {a:ZMod M}
 (ha:a∈A) (h1:1≤ m a) :
 wordSum A (vi m a)+a=wordSum A m:=by
 unfold wordSum;have b:=as2 A (fun x=>(vi m a x:ZMod M)*x) ha;have c:=as2 A (fun x=>(m x:ZMod M)*x) ha;have d: ∑ x∈A.erase a,(vi m a x:ZMod M)*x= ∑ x∈A.erase a,(m x:ZMod M)*x:=
  sum_congr rfl fun x hx=>by simp[vi,ne_of_mem_erase hx]
 have e:(vi m a a:ZMod M)=(m a:ZMod M) - 1:=by
  simp[vi,Nat.cast_sub h1]
 rw[← b,← c,d,e];ring
lemma vZ {M:ℕ} {A:Finset (ZMod M)} {s:ℕ} {m:ZMod M→ℕ} {a:ZMod M}
 (hm:IsWordOf A s m) (ha:a∈A) :
 IsWordOf A (s+1) (vf m a):=
 ⟨fun x hx=>by unfold vf;split_ifs with h;exact absurd (h ▸ ha) hx;exact hm.1 x hx,by
  have b:=as2 A (vf m a) ha;have c:=as2 A m ha;have d: ∑ x∈A.erase a,vf m a x= ∑ x∈A.erase a,m x:=
   sum_congr rfl fun x hx=>if_neg (ne_of_mem_erase hx)
  have e:=hm.2;rw[← b,show vf m a a=m a+1 from if_pos rfl,d];rw[← c] at e;omega⟩
lemma w1 {M:ℕ} {A:Finset (ZMod M)} {m:ZMod M→ℕ} {a:ZMod M} (ha:a∈A) :
 wordSum A (vf m a)=wordSum A m+a:=by
 unfold wordSum;have b:=as2 A (fun x=>(vf m a x:ZMod M)*x) ha;have c:=as2 A (fun x=>(m x:ZMod M)*x) ha;have d: ∑ x∈A.erase a,(vf m a x:ZMod M)*x= ∑ x∈A.erase a,(m x:ZMod M)*x:=
  sum_congr rfl fun x hx=>by simp[vf,ne_of_mem_erase hx]
 rw[← b,← c,d,show vf m a a=m a+1 from if_pos rfl,nca,Nat.cast_one];ring
def va {M:ℕ} (b:ZMod M) (V:Finset (ZMod M)):ZMod M→ℕ:=
 fun x=>(if x=b then 2 else 0)+(if x∈V then 1 else 0)
lemma vk {M:ℕ} {A V:Finset (ZMod M)} {b:ZMod M} (hb:b∈A) (hVA:V⊆A) :
 IsWordOf A (#V+2) (va b V)∧2≤ va b V b∧wordSum A (va b V)=2*b+ ∑ x∈V,x:=by
 refine ⟨⟨fun x hx=>by unfold va;simp[show x≠ b from fun h=>hx (h ▸ hb),show x∉V from fun h=>hx (hVA h)],by
  unfold va;rw[sad,show ∑ x∈A,(if x=b then 2 else 0)=2 by simp[hb],
   show (∑ x∈A,if x∈V then 1 else 0)=#V from (vF hVA).2];omega⟩,by unfold va;simp,by
  unfold wordSum va
  have: ∑ x∈A,(((if x=b then 2 else 0)+(if x∈V then 1 else 0):ℕ):ZMod M)*x=
   (∑ x∈A,if x=b then (2:ZMod M)*x else 0)+wordSum A (ve V):=by
   unfold wordSum ve;rw[← sad]
   exact sum_congr rfl fun x _ => by push_cast;split_ifs <;> ring
  rw[this,show (∑ x∈A,if x=b then (2:ZMod M)*x else 0)=2*b by simp[hb],vG hVA]⟩
lemma vO {M:ℕ} {A W:Finset (ZMod M)} (hA:IsValidMod A) (hWA:W⊆A)
 {m:ZMod M→ℕ} (hm:IsWordOf A #W m) {b:ZMod M} (hb:b∈A) (h2:2≤ m b)
 (hs:wordSum A m= ∑ x∈W,x):False:=by
 have:=z1 hA hWA m hm.2 hs b hb
 split_ifs at this <;> omega
lemma wa {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A) {s:ℕ}
 {m1 m2:ZMod M→ℕ} (h1:IsWordOf A s m1) (h2:IsWordOf A (#A - s) m2)
 (hsle:s≤#A) (hsum:wordSum A m1+wordSum A m2= ∑ x∈A,x) :
 ∀ x∈A,m1 x+m2 x=1:=by
 refine hA (fun x=>m1 x+m2 x) ?_ ?_
 · rw[sad,h1.2,h2.2];omega
 · calc ∑ x∈A,((m1 x+m2 x:ℕ):ZMod M)*x
       =wordSum A m1+wordSum A m2:=by
           unfold wordSum;rw[← sad]
           exact sum_congr rfl fun x _ => by push_cast;ring
     _ = ∑ x∈A,x:=hsum
lemma vX {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A) (s:ℕ) :
 vd A s=vv A s∪lK A s∧
 Disjoint (vv A s) (lK A s)∧
 #(vv A s)=Nat.choose #A s∧
 #(vd A s)=Nat.choose #A s+#(lK A s):=by
 have a:vd A s=vv A s∪lK A s:=by
  ext z;simp only[vd,vv,lK,mf,mem_univ,true_and,mu,mi,qmp]
  constructor
  · rintro ⟨m,hm,hz⟩
    by_cases k:∃ b∈A,2≤ m b
    · exact oR ⟨m,hm,k,hz⟩
    · push Not at k
      let W:=A.filter fun x=>m x=1
      have c:W⊆A:=fsu _ _
      have d:∀ x∈A,m x=if x∈W then 1 else 0:=fun x hx=>by
       have:=k x hx;simp only[W,mf,hx,true_and];split_ifs <;> omega
      left;refine ⟨W,⟨c,?_⟩,?_⟩
      · have e:=sum_congr rfl d;rw[sbl,Nat.cast_id] at e
        have:A.filter (·∈W)=W:=by ext x;simp only[mf];exact ⟨fun h=>h.2,fun h=>⟨c h,h⟩⟩
        rw[this] at e;exact e.symm.trans hm.2
      · rw[← hz];unfold wordSum
        calc ∑ x∈W,x= ∑ x∈A,if x∈W then x else 0:=by rw[← sum_filter];refine sum_congr ?_ fun _ _ => rfl;ext x;simp only[mf];exact ⟨fun h=>⟨c h,h⟩,fun h=>h.2⟩
          _ = ∑ x∈A,(m x:ZMod M)*x:=sum_congr rfl fun x hx=>by rw[d x hx];split_ifs <;> simp
  · rintro (⟨W,⟨c,hWc⟩,rfl⟩ | ⟨m,hm,_,hz⟩)
    · exact ⟨ve W,by rw[← hWc];exact vF c,vG c⟩
    · exact ⟨m,hm,hz⟩
 have f:Disjoint (vv A s) (lK A s):=
  dl.mpr fun z h1 h2=>by
   rcases mi.mp h1 with ⟨W,hWp,rfl⟩;rcases (mf.mp h2).2 with ⟨m,hm,⟨b,hbA,h2b⟩,hz⟩;have ⟨c,hWc⟩:=qmp.mp hWp;exact vO hA c (hWc ▸ hm) hbA h2b hz
 have g:#(vv A s)=Nat.choose #A s:=by
  rw[vv,card_image_of_injOn,card_powersetCard];intro W1 h1 W2 h2 hs;have ⟨h1A,h1c⟩:=qmp.mp h1;have ⟨h2A,h2c⟩:=qmp.mp h2;have j:=z1 hA h2A (ve W1)
   (by rw[(vF h1A).2,h1c,h2c]) (by change wordSum A (ve W1)=_;rw[vG h1A];exact hs)
  ext x;by_cases hx:x∈A
  · have h:=j x hx;unfold ve at h;split_ifs at h <;> first | exact iff_of_true ‹_› ‹_› | exact iff_of_false ‹_› ‹_› | omega
  · exact ⟨fun h=>absurd (h1A h) hx,fun h=>absurd (h2A h) hx⟩
 refine ⟨a,f,g,?_⟩;rw[a,cud f,g]
lemma wI {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A) {s:ℕ} (hs:s≤#A) :
 #(lK A s)+#(lK A (#A - s))+Nat.choose #A s≤ M:=by
 let σ:= ∑ x∈A,x
 let Cset:=(vd A (#A - s)).image fun z=>σ - z
 have a:Disjoint (lK A s) Cset:=
  dl.mpr fun z h1 h2=>by
   rcases (mf.mp h1).2 with ⟨m1,hm1,⟨b,hbA,h2b⟩,hz1⟩;rcases mi.mp h2 with ⟨w,hw,hzw⟩;rcases (mf.mp hw).2 with ⟨m2,hm2,hz2⟩
   have hall:=wa hA hm1 hm2 hs (by rw[hz1,hz2];linear_combination -hzw) b hbA
   omega
 have c:#Cset=#(vd A (#A - s)):=
  card_image_of_injective _ (fun x y h=>by linear_combination -h)
 have d:#(lK A s)+#Cset≤ M:=by
  rw[← cud a];exact (card_le_univ _).trans_eq (ZMod.card M)
 rw[c,(vX hA (#A - s)).2.2.2,Nat.choose_symm hs] at d;omega
lemma vs {M:ℕ} {A:Finset (ZMod M)} {s:ℕ} {z b:ZMod M} :
 b∈pL A s z↔b∈A∧∃ V∈(A.erase b).powersetCard (s - 2),2*b+ ∑ x∈V,x=z:=by
 classical
 simp only[pL,mf]
lemma w3 {M:ℕ} {A:Finset (ZMod M)} {s:ℕ} {z b:ZMod M} :
 b∈tL A s z↔b∈A∧∃ V∈A.powersetCard (s - 2),b∈V∧2*b+ ∑ x∈V,x=z:=by
 classical
 simp only[tL,mf]
lemma wm {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {s:ℕ} (n:2≤ s) {z:ZMod M} :
 (∀ b∈pL A s z,∀ V∈(A.erase b).powersetCard (s - 2),
  2*b+ ∑ x∈V,x=z→∀ b' ∈pL A s z,b' ∉V)∧
 (2≤#(pL A s z)→#(pL A s z)≤#A - (s - 1)):=by
 have a:∀ b∈pL A s z,∀ V∈(A.erase b).powersetCard (s - 2),
  2*b+ ∑ x∈V,x=z→∀ b' ∈pL A s z,b' ∉V:=by
  intro b hb V hV hz b' hb' hb'V;have ⟨hbA,_⟩:=vs.mp hb;have ⟨hb'A,V',hV',hz' ⟩:=vs.mp hb';have ⟨hVE,hVc⟩:=qmp.mp hV;have ⟨hV'E,hV'c⟩:=qmp.mp hV';have c:b≠ b':=fun h=>(me.mp (hVE hb'V)).1 h.symm;have d:V⊆A:=hVE.trans (es _ _);have e:V' ⊆A:=hV'E.trans (es _ _);by_cases ha:b∈V'
  ·
   have f:insert b (V.erase b')⊆A:=is2 hbA ((es _ _).trans d);have g:insert b' (V'.erase b)⊆A:=is2 hb'A ((es _ _).trans e);have j:b∉V.erase b':=fun h=>(me.mp (hVE (qme h))).1 rfl;have k:b' ∉V'.erase b:=fun h=>(me.mp (hV'E (qme h))).1 rfl;have l:=cem hb'V;have hc2:=cem ha;have m:=as2 V id hb'V;dsimp[id] at m;have n:=as2 V' id ha;dsimp[id] at n;have o:=z1 hA g (ve (insert b (V.erase b')))
    (by rw[(vF f).2,cin j,cin k];omega)
    (by change wordSum A (ve (insert b (V.erase b')))=_;rw[vG f,sum_insert j,sum_insert k];linear_combination hz - hz' +m - n)
   have p:=o b hbA;unfold ve at p;simp only[mem_insert_self,itt] at p;simp only[mn,me,c,false_or,ne_eq,not_true_eq_false,false_and,itf] at p;omega
  ·
   have g:insert b' V' ⊆A:=is2 hb'A e;have q:b' ∉V':=fun h=>(me.mp (hV'E h)).1 rfl;have l:=cem hb'V;have m:=as2 V id hb'V;dsimp[id] at m;have ⟨hw,h2b,hws⟩:=vk hbA (show V.erase b' ⊆A from (es _ _).trans d)
   exact vO hA g (by rw[cin q];rw[l] at hw;convert hw using 1;have:=cp.mpr ⟨b',hb'V⟩;omega)
    hbA h2b (by rw[hws,sum_insert q];linear_combination hz - hz' +m)
 refine ⟨a,fun hge2=>?_⟩
 rcases one_lt_card.mp (by omega:1<#(pL A s z)) with ⟨b1,hb1,b2,hb2,hne⟩;have ⟨hb1A,V1,hV1,hz1⟩:=vs.mp hb1;have ⟨hb2A,V2,hV2,hz2⟩:=vs.mp hb2;have r:V1⊆A\pL A s z:=fun x hx=>msd.mpr
  ⟨qme ((qmp.mp hV1).1 hx),fun hxp=>a b1 hb1 V1 hV1 hz1 x hxp hx⟩
 have t:V2⊆A\pL A s z:=fun x hx=>msd.mpr
  ⟨qme ((qmp.mp hV2).1 hx),fun hxp=>a b2 hb2 V2 hV2 hz2 x hxp hx⟩
 have u:V1≠ V2:=fun h=>by
  rw[h] at hz1;exact hne (hinj hb1A hb2A (by linear_combination hz1 - hz2))
 have v:(V2\V1).Nonempty:=by
  by_contra he;rw[nne2,sdiff_eq_empty_iff_subset] at he
  exact u (eq_of_subset_of_card_le he (by rw[(qmp.mp hV1).2,(qmp.mp hV2).2])).symm
 rcases v with ⟨w,hw⟩;have y:=clc (is2 (t (msd.mp hw).1) r);rw[cin (msd.mp hw).2,(qmp.mp hV1).2,
  card_sdiff_of_subset (fun x hx=>(vs.mp hx).1)] at y
 omega
lemma vj {M:ℕ} {A V1 V2:Finset (ZMod M)} (hA:IsValidMod A)
 (h1:V1⊆A) (h2:V2⊆A) (hc:#V1=#V2) (hs: ∑ x∈V1,x= ∑ x∈V2,x):V1=V2:=by
 have a:=z1 hA h2 (ve V1) (by rw[(vF h1).2,hc])
  (by change wordSum A (ve V1)=_;rw[vG h1];exact hs)
 ext x;by_cases hx:x∈A
 · have h:=a x hx;unfold ve at h;split_ifs at h <;> first | exact iff_of_true ‹_› ‹_› | exact iff_of_false ‹_› ‹_› | omega
 · exact ⟨fun h=>absurd (h1 h) hx,fun h=>absurd (h2 h) hx⟩
lemma w4 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {s:ℕ} (hq:2≤ s) {z:ZMod M}
 (hx1:1≤#(pL A s z)) :
 (s - 2)+#(pL A s z)+(if 2≤#(pL A s z)+#(tL A s z) then 1 else 0)≤
 #(A.filter fun a=>v8 A a s z):=by
 set P:=pL A s z
 set T:=tL A s z
 have c:Disjoint P T:=dl.mpr fun b hbP hbT=>by
  have ⟨hbA,V,hV,hz⟩:=vs.mp hbP;have ⟨_,W,hW,hbW,hzw⟩:=w3.mp hbT;have d:=vj hA ((qmp.mp hV).1.trans (es _ _))
   (qmp.mp hW).1 (by rw[(qmp.mp hV).2,(qmp.mp hW).2])
   (by linear_combination hz - hzw)
  exact (me.mp ((qmp.mp hV).1 (d ▸ hbW))).1 rfl
 rcases cp.mp hx1 with ⟨b0,hb0⟩;have ⟨hb0A,V0,hV0,hz0⟩:=vs.mp hb0;have e:V0⊆A:=(qmp.mp hV0).1.trans (es _ _);have f:#V0=s - 2:=(qmp.mp hV0).2;have g:=(wm hA hinj hq (z:=z)).1;have j:Disjoint P V0:=dl.mpr fun b hb hV=>g b0 hb0 V0 hV0 hz0 b hb hV
 have k:P∪V0⊆A.filter fun a=>v8 A a s z:=fun a ha=>by
  rcases mu.mp ha with haP | haV
  · have ⟨haA,Va,hVa,hza⟩:=vs.mp haP;have l:=(qmp.mp hVa).1.trans (es _ _);have ⟨hw,h2a,hws⟩:=vk haA l
    exact mf.mpr ⟨haA,va a Va,by rw[(qmp.mp hVa).2,show s - 2+2=s by omega] at hw;exact hw,by omega,hws.trans hza⟩
  · have ⟨hw,_,hws⟩:=vk hb0A e
    exact mf.mpr ⟨e haV,va b0 V0,by rw[f,show s - 2+2=s by omega] at hw;exact hw,by unfold va;simp[haV],hws.trans hz0⟩
 split_ifs with hge2
 · have m:∃ b1∈P∪T,b1≠ b0:=by
    have hc:#(P∪T)=#P+#T:=cud c
    rcases one_lt_card.mp (by omega:1<#(P∪T)) with ⟨x,hx,y,hy,hxy⟩;by_cases hx0:x=b0
    · exact ⟨y,hy,fun h=>hxy (hx0.trans h.symm)⟩
    · exact ⟨x,hx,hx0⟩
   rcases m with ⟨b1,hb1,hb10⟩
   have n:∃ w∈A,v8 A w s z∧w∉P∪V0:=by
    have o:∃ V1⊆A,#V1=s - 2∧2*b1+ ∑ x∈V1,x=z∧b1∈A∧(∀ p∈P,p∉V1∨b1∈T):=by
     rcases mu.mp hb1 with hP | hT
     · have ⟨hA1,V1,hV1,hz1⟩:=vs.mp hP
       exact ⟨V1,(qmp.mp hV1).1.trans (es _ _),
        (qmp.mp hV1).2,hz1,hA1,fun p hp=>oL (g b1 hP V1 hV1 hz1 p hp)⟩
     · have ⟨hA1,V1,hV1,_,hz1⟩:=w3.mp hT;exact ⟨V1,(qmp.mp hV1).1,(qmp.mp hV1).2,hz1,hA1,fun _ _ => oR hT⟩
    rcases o with ⟨V1,hV1A,hV1c,hz1,hb1A,_⟩
    have q:V1≠ V0:=fun h=>by rw[h] at hz1;exact hb10 (hinj hb1A hb0A (by linear_combination hz1 - hz0))
    have r:(V1\V0).Nonempty:=by
     by_contra he;rw[nne2,sdiff_eq_empty_iff_subset] at he
     exact q (eq_of_subset_of_card_le he (by rw[f,hV1c]))
    rcases r with ⟨w,hw⟩;have t:=(msd.mp hw).1;have u:=(msd.mp hw).2
    have v:w∉P:=fun hwP=>by
     rcases mu.mp hb1 with h1P | h1T
     · have ⟨_,V1',hV1',hz1' ⟩:=vs.mp h1P;have heq:=vj hA hV1A ((qmp.mp hV1').1.trans (es _ _))
        (by rw[hV1c,(qmp.mp hV1').2]) (by linear_combination hz1 - hz1')
       exact g b1 h1P V1' hV1' hz1' w hwP (heq ▸ t)
     · have ⟨hwA,Vw,hVw,hzw⟩:=vs.mp hwP
       have hf:=(qmp.mp hVw).1.trans (es _ _);have hg:w∉Vw:=fun h=>(me.mp ((qmp.mp hVw).1 h)).1 rfl;have hh:w≠ b1:=fun h=>dl.mp c hwP (h ▸ h1T);by_cases hac:b1∈Vw
       · have hS1A:insert b1 (V1.erase w)⊆A:=is2 hb1A ((es _ _).trans hV1A);have hi:insert w (Vw.erase b1)⊆A:=is2 hwA ((es _ _).trans hf);have ⟨_,V1t,hV1t,hb1V1t,hzt⟩:=w3.mp h1T;have hj:V1=V1t:=vj hA hV1A (qmp.mp hV1t).1
          (by rw[hV1c,(qmp.mp hV1t).2]) (by linear_combination hz1 - hzt)
         have hk:b1∈V1:=hj ▸ hb1V1t;have hl:b1∈V1.erase w:=me.mpr ⟨hh.symm,hk⟩;have hm:=cem t;have hc2:=cem hac;have ho:=as2 V1 id t;dsimp[id] at ho;have hq:=as2 Vw id hac;dsimp[id] at hq;have hr:(V1.erase w).erase b1⊆A:=((es _ _).trans (es _ _)).trans hV1A
         exact vO hA hi (by
          have:#(V1.erase w)=#(Vw.erase b1):=by rw[hm,hc2,hV1c,(qmp.mp hVw).2]
          have hs:#(insert w (Vw.erase b1))=#(V1.erase w)+1:=by rw[cin (fun h=>hg (qme h)),this]
          have hm1:IsWordOf A (#(V1.erase w)+1) (va b1 ((V1.erase w).erase b1)):=by
           have hce:=cem hl;have hp:=(vk hb1A hr).1
           rw[hce] at hp;have:=cp.mpr ⟨b1,hl⟩;convert hp using 1;omega
          rw[hs];exact hm1)
          hb1A (by unfold va;simp) (by
           rw[(vk hb1A hr).2.2,sum_insert (fun h=>hg (qme h))];have hsb:=as2 (V1.erase w) id hl;dsimp[id] at hsb
           linear_combination hz1 - hzw+ho+hsb - hq)
       · have ⟨hw1,h2b1,hws⟩:=vk hb1A (show V1.erase w⊆A from (es _ _).trans hV1A);have hm:=cem t;have ho:=as2 V1 id t;dsimp[id] at ho;exact vO hA (is2 hwA hf)
          (by rw[cin hg,(qmp.mp hVw).2];convert hw1 using 1;rw[hm,hV1c];have:=cp.mpr ⟨w,t⟩;omega)
          hb1A h2b1 (by rw[hws,sum_insert hg];linear_combination hz1 - hzw+ho)
    have ⟨hw1,_,hws⟩:=vk hb1A hV1A
    exact ⟨w,hV1A t,⟨va b1 V1,by rw[hV1c,show s - 2+2=s by omega] at hw1;exact hw1,by unfold va;simp[t],hws.trans hz1⟩,
     fun hu=>(mu.mp hu).elim v u⟩
   rcases n with ⟨w,hwA,hwU,hw_out⟩;have hc:=clc (is2 (mf.mpr ⟨hwA,hwU⟩) k);rw[cin hw_out,cud j,f] at hc;omega
 · have hc:=clc k;rw[cud j,f] at hc;omega
lemma wt {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A) {s:ℕ} (hs2:2≤ s) (hsn:s≤#A) :
 ∑ z∈lK A s,#(A.filter fun a=>¬ v8 A a s z)+#A*Nat.choose (#A - 1) (s - 2)+#A*#(lK A (s - 1))=
 #A*#(lK A s):=by
 have b:∀ a∈A,#((vd A s).filter fun z=>v8 A a s z)=#(vd A (s - 1)):=by
  intro a ha
  have c:(vd A s).filter (fun z=>v8 A a s z)=(vd A (s - 1)).image (fun w=>w+a):=by
   ext z;simp only[mf,mi,vd,mem_univ,true_and]
   constructor
   · rintro ⟨_,m,hm,h1,hz⟩
     exact ⟨wordSum A (vi m a),⟨vi m a,vV hm ha h1,rfl⟩,by rw[vS ha h1,hz]⟩
   · rintro ⟨w,⟨m,hm,hw⟩,hz⟩;have d:=vZ hm ha
     rw[show s - 1+1=s by omega] at d
     have e:wordSum A (vf m a)=z:=by rw[w1 ha,hw,hz]
     exact ⟨⟨vf m a,d,e⟩,vf m a,d,by unfold vf;simp,e⟩
  rw[c,card_image_of_injective _ (fun x y h=>add_right_cancel h)]
 have f: ∑ z∈vd A s,#(A.filter fun a=>v8 A a s z)=#A*#(vd A (s - 1)):=by
  simp_rw[card_filter];rw[sum_comm]
  calc ∑ a∈A,∑ z∈vd A s,(if v8 A a s z then 1 else 0)
      = ∑ a∈A,#((vd A s).filter fun z=>v8 A a s z):=sum_congr rfl fun a _ => by rw[card_filter]
    _ = ∑ _a∈A,#(vd A (s - 1)):=sum_congr rfl b
    _ = #A*#(vd A (s - 1)):=by rw[sct,smul_eq_mul]
 have g: ∑ z∈vd A s,#(A.filter fun a=>¬ v8 A a s z)+#A*#(vd A (s - 1))=#A*#(vd A s):=by
  rw[← f,← sad]
  calc ∑ z∈vd A s,(#(A.filter fun a=>¬ v8 A a s z)+#(A.filter fun a=>v8 A a s z))
      = ∑ _z∈vd A s,#A:=sum_congr rfl fun z _ => by
          have:=card_filter_add_card_filter_not (s:=A) (p:=fun a=>v8 A a s z);rw[add_comm] at this;exact this
    _ = #A*#(vd A s):=by rw[sct,smul_eq_mul,mul_comm]
 have ⟨hSq,hdisj,hsub_c,hSc⟩:=vX hA s;have j:=(vX hA (s - 1)).2.2.2;rw[hSq,sum_union hdisj] at g
 have k: ∑ z∈vv A s,#(A.filter fun a=>¬ v8 A a s z)=(#A - s)*Nat.choose #A s:=by
  rw[vv,sum_image]
  · calc ∑ W∈A.powersetCard s,#(A.filter fun a=>¬ v8 A a s (∑ x∈W,x))
        = ∑ _W∈A.powersetCard s,(#A - s):=sum_congr rfl fun W hW=>by
            have ⟨hWA,hWc⟩:=qmp.mp hW
            have hf:(A.filter fun a=>¬ v8 A a s (∑ x∈W,x))=A\W:=by
              ext a;simp only[mf,msd]
              constructor
              · rintro ⟨haA,hn⟩;refine ⟨haA,fun haW=>hn ⟨ve W,hWc ▸ vF hWA,by unfold ve;simp[haW],vG hWA⟩⟩
              · rintro ⟨haA,ha_nW⟩;refine ⟨haA,fun ⟨m,hm,h1,hz⟩=>?_⟩
                have:=z1 hA hWA m (by rw[hm.2,hWc]) hz a haA
                simp[ha_nW] at this;omega
            rw[hf,card_sdiff_of_subset hWA,hWc]
      _ = (#A - s)*Nat.choose #A s:=by rw[sct,card_powersetCard,smul_eq_mul,mul_comm]
  · intro W1 h1 W2 h2 hs;exact vj hA (qmp.mp h1).1 (qmp.mp h2).1
     (by rw[(qmp.mp h1).2,(qmp.mp h2).2]) hs
 have hpascal:Nat.choose #A (s - 1)=Nat.choose (#A - 1) (s - 1)+Nat.choose (#A - 1) (s - 2):=by
  conv_lhs=>rw[show #A=(#A - 1)+1 by omega,show s - 1=(s - 2)+1 by omega]
  rw[Nat.choose_succ_succ,show (s - 2).succ=s - 1 by omega,add_comm]
 have habs:Nat.choose #A s*s=#A*Nat.choose (#A - 1) (s - 1):=by
  have:=Nat.add_one_mul_choose_eq (#A - 1) (s - 1)
  rw[show #A - 1+1=#A by omega,show s - 1+1=s by omega] at this;linarith
 have hsub_id:(#A - s)*Nat.choose #A s+#A*Nat.choose #A (s - 1)=#A*Nat.choose #A s+#A*Nat.choose (#A - 1) (s - 2):=by
  have:(#A - s)*Nat.choose #A s+Nat.choose #A s*s=#A*Nat.choose #A s:=by
   rw[mul_comm (Nat.choose #A s) s,← Nat.add_mul,Nat.sub_add_cancel hsn]
  nlinarith
 rw[k,cud hdisj,hsub_c,j] at g;nlinarith
lemma wv {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 {k:ℕ} (hk1:1≤ k) (hkn:k≤#A - 1)
 {V:Finset (ZMod M)} (hV:V∈((A.erase b).erase a).powersetCard (k - 1))
 (hu1:v8 A a (k+1) (2*b+ ∑ x∈V,x))
 (hu2:v8 A b (#A - k+1) (2*a+ ∑ x∈((A.erase b).erase a)\V,x)) :
 z0 A (insert b V) b a=true:=by
 let E:=(A.erase b).erase a
 have ⟨hVE,hVc⟩:=qmp.mp hV;have c:E⊆A:=(es _ _).trans (es _ _);rcases hu1 with ⟨m1,hm1,ha1,hz1⟩;rcases hu2 with ⟨m2,hm2,hb2,hz2⟩
 let m1':=vi m1 a
 let m2':=vi m2 b
 have d:IsWordOf A k m1':=by have:=vV hm1 haA ha1;simpa using this
 have e:IsWordOf A (#A - k) m2':=by have:=vV hm2 hbA hb2;simpa using this
 have f: ∑ x∈V,x+ ∑ x∈E\V,x= ∑ x∈E,x:=by rw[← sum_union disjoint_sdiff_self_right,Finset.union_sdiff_of_subset hVE]
 have g:a+b+ ∑ x∈E,x= ∑ x∈A,x:=by
  have h1:=as2 A id hbA;have h2:=as2 (A.erase b) id (me.mpr ⟨hba.symm,haA⟩);dsimp[id] at h1 h2;linear_combination h1+h2
 have j:wordSum A m1' +wordSum A m2' = ∑ x∈A,x:=by
  have s1:=vS haA ha1;have s2:=vS hbA hb2
  linear_combination s1+s2+hz1+hz2+f+g
 have l:=wa hA d e (by omega) j
 let S:=A.filter fun x=>m1' x=1
 have m:S⊆A:=fsu _ _
 have n:∀ x∈A,m1' x=ve S x:=fun x hx=>by
  have:=l x hx;unfold ve;simp only[S,mf,hx,true_and];split_ifs <;> omega
 have o:#S=k:=by
  have:=sum_congr rfl n
  rw[show ∑ x∈A,ve S x=#S from (vF m).2] at this;exact this.symm.trans d.2
 have p: ∑ x∈S,x=wordSum A m1':=by
  rw[← vG m];unfold wordSum
  exact sum_congr rfl fun x hx=>by rw[n x hx]
 have q:2*b+ ∑ x∈V,x=a+ ∑ x∈S,x:=by rw[p];linear_combination -vS haA ha1 - hz1
 have r:a∈S:=by
  by_contra hna
  have s:b∉V:=fun h=>(me.mp (qme (hVE h))).1 rfl;have ⟨hw,h2b,hws⟩:=vk hbA (hVE.trans c);exact vO hA (is2 haA m)
   (by rw[cin hna,o,hVc] at*;convert hw using 1;omega)
   hbA h2b (by rw[hws,sum_insert hna];exact q)
 let W:=S.erase a
 have t:W⊆A.erase a:=erase_subset_erase a m
 have u:#W=#V:=by rw[cem r,o,hVc]
 have v:2*b+ ∑ x∈V,x=2*a+ ∑ x∈W,x:=by
  have hs:=as2 S id r;dsimp[id] at hs;change 2*b+_ = 2*a+ ∑ x∈S.erase a,x;linear_combination q - hs
 have s:b∉V:=fun h=>(me.mp (qme (hVE h))).1 rfl;refine decide_eq_true ⟨W,t,?_,?_⟩
 · rw[erase_insert s];exact u
 · rw[erase_insert s];exact v
lemma wi {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 {b a:ZMod M} (haA:a∈A)
 {V W:Finset (ZMod M)} (hVE:V⊆(A.erase b).erase a) (hWE:W⊆(A.erase b).erase a)
 (hWc:#W=#V) (hsum:2*b+ ∑ x∈V,x=2*a+ ∑ x∈W,x)
 {u:ZMod M} (hu:u∈V\W) :
 ¬ v8 A a (#V+1) (2*b+ ∑ x∈V.erase u,x):=by
 rintro ⟨m,hm,ha1,hz⟩
 have c:(A.erase b).erase a⊆A:=(es _ _).trans (es _ _);have d:=(msd.mp hu).1;have e:=(msd.mp hu).2;have f:a∉W:=fun h=>(me.mp (hWE h)).1 rfl;have g:u≠ a:=(me.mp (hVE d)).1
 have j:u∉insert a W:=by simp[g,e]
 let L:=vi m a
 have hL:IsWordOf A #V L:=by have:=vV hm haA ha1;simpa using this
 let m':=vf L u
 have k:IsWordOf A (#V+1) m':=vZ hL (c (hVE d));have hS:insert a W⊆A:=is2 haA (hWE.trans c)
 have l:#(insert a W)=#V+1:=by rw[cin f,hWc]
 have n:=as2 V id d;dsimp[id] at n
 have o:wordSum A m' = ∑ x∈insert a W,x:=by
  rw[w1 (c (hVE d)),sum_insert f]
  linear_combination vS haA ha1+hz+n+hsum
 have p:=z1 hA hS m' (by rw[k.2,l]) o u (c (hVE d))
 unfold ve at p;rw[if_neg j] at p
 have hpos:1≤ m' u:=by unfold m' vf;simp
 omega
structure MedVars where
 n:Nat
 hFix:Nat
 uWin:Nat
 p:Int→ Int→ℚ
 T:ℚ
 H:ℚ
 x:Int→ Int→ Nat→ Nat→ℚ
 rho:ℚ
 U:Nat→ℚ
 Z:Nat→ Nat→ Nat→ℚ
 v:Nat→ Nat→ℚ
 q:Nat→ℚ
def iComb (a b:Int):Nat:=
 if a<0 || b<0 || b >a then 0 else Nat.choose a.toNat b.toNat
def vc:List (Int×Int):=
 [(-1,-2),(-1,0),(-1,1),(-1,2),(-1,3),(-1,4),(-1,5),
  (0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,-2),(2,0)]
def vp:List (Int×Int):=
 [(-1,-2),(-1,0),(-1,1),(-1,2),(-1,3),(-1,4),(-1,5),(0,0),(0,1)]
def medD (n:Nat):Nat:=n*(n - 1) / 2
def vq (n uWin:Nat):Nat:=max 2 (n / 2 - uWin)
def vr (n:Nat):Nat:=(n+1) / 2+1
def mN (n:Nat):Nat:=2^n
def v5 (n:Nat) (m j:Int) (t r:Nat):Bool:=
 (m== -1 || m== 0) && (t≤2) && (2≤ r) && (2*r+2 - t≤ n) &&
 !(t== 0 && (j== -2 || r< j.toNat || (m== 0 && j== 1)))
def zL (n s:Nat):List (Nat×Nat):=
 let h:=s - 2
 let l:=n - (s - 1)
 if h== 0 then [(1,0)]
 else (List.range (l+1)).flatMap fun x=>
  let ylo:=if x== 0 then 1 else 0
  (List.range (n - x+1 - ylo)).map fun dy=>(x,ylo+dy)
def xV (n s:Nat):List Nat:=
 let h:=s - 2
 let l:=n - (s - 1)
 if h== 0 then [1] else (List.range l).map (·+1)
def vn (V:MedVars) (t r:Nat):ℚ:=
 if r== 1 then
  (1 / 4:ℚ)*(vc.filter (·.1== (t:Int))).foldl (fun acc c=>acc+V.p c.1 c.2) 0
 else
  vp.foldl (fun acc c=>if v5 V.n c.1 c.2 t r then acc+V.x c.1 c.2 t r else acc) 0
def vC (V:MedVars):ℚ:=V.p (-1) 4 - V.p 1 4+2*V.p 1 3+V.T
def vw (V:MedVars):ℚ:=V.p (-1) 5+2*V.p 1 4
def vE (V:MedVars):ℚ:=V.p (-1) 3 - V.p 1 3+2*V.p 1 2 - 2*V.T
def vu (n t r i s:Nat):Nat:=
 let h:=s - 2
 let d:=medD n
 let c1:=iComb (2 - (t:Int)) ((i:Int) - (t:Int))
 let c2:=iComb ((n:Int) - 2 - 2*(r:Int)+(t:Int)) ((h:Int) - (r:Int) - (i:Int)+(t:Int))
 d*(2^(2*r))*c1*c2
def vD (n k r:Nat) (mult:Nat):ℚ:=
 let denom:=Nat.choose (n - 2) (k - 1)
 let top:Int:=(n:Int) - 2 - 2*(r:Int)
 let bot:Int:=(k:Int) - 1 - (r:Int)
 if denom== 0 then 0 else ((mult*(2^(2*r))*iComb top bot:Nat):ℚ) / (denom:ℚ)
def vI (j:Int):ℚ:=
 if j== 1 then 9 / 64 else 1 / (2^(j.toNat+2):ℚ)
def medB:ℚ:=67 / 256
def vA:ℚ:=3 / 512
def v2 (V:MedVars) (tid:Nat) (a1 a2:Int):ℚ:=
 let n:=V.n
 let d:ℚ:=(medD n:ℚ)
 let tN:ℚ:=(mN n:ℚ)
 let sumM2 (m j:Int):ℚ:=
  (16:ℚ)*((if v5 n m j 0 2 then V.x m j 0 2 else 0)+
   (if v5 n m j 1 2 then V.x m j 1 2 else 0)+
   (if v5 n m j 2 2 then V.x m j 2 2 else 0))
 let sumM3 (m j:Int):ℚ:=
  (64:ℚ)*((if v5 n m j 0 3 then V.x m j 0 3 else 0)+
   (if v5 n m j 1 3 then V.x m j 1 3 else 0)+
   (if v5 n m j 2 3 then V.x m j 2 3 else 0))
 let sumF (m j:Int):ℚ:=
  [0,1,2].foldl (fun acc t=>
   (List.range (n / 2+1)).foldl (fun a r=>
    if v5 n m j t r then a+V.x m j t r else a) acc) 0
 let sumFprop (m j:Int):ℚ:=
  (List.range (n / 2+1)).foldl (fun a r=>
   if v5 n m j 0 r then a+V.x m j 0 r else a) 0
 let sumEnd (m j:Int):ℚ:=
  [0,1,2].foldl (fun acc t=>
   (List.range (n / 2+1)).foldl (fun a r=>
    if v5 n m j t r && (t== 2 || r< j.toNat) then a+V.x m j t r else a) acc) 0
 let sumZ (s:Nat) (f:Nat→ Nat→ℚ):ℚ:=
  (zL n s).foldl (fun acc p=>acc+f p.1 p.2*V.Z s p.1 p.2) 0
 let sumV (s:Nat) (f:Nat→ℚ):ℚ:=
  (xV n s).foldl (fun acc x=>acc+f x*V.v s x) 0
 let sumR (i s:Nat):ℚ:=
  [0,1,2].foldl (fun acc t=>
   (List.range (n / 2+1)).foldl (fun a r=>
    if 1≤ r && 2*r+2 - t≤ n then
     a+((vu n t r i s:ℚ) / tN)*vn V t r
    else a) acc) 0
 let sumE (k:Nat) (useR:Bool):ℚ:=
  (List.range (n / 2+1)).foldl (fun a r=>
   if 1≤ r && 2*r+2≤ n then
    a+vD n k r (if useR then r else 1)*vn V 0 r
   else a) 0
 match tid with
 | 0=>(10:ℚ) / tN*V.H - sumZ 5 (fun x y=>if 3≤ x && 1≤ y then 1 else 0)
 | 1=>(4:ℚ) / tN*V.H - sumZ 5 (fun x _ => if 4≤ x then 1 else 0)
 | 2=>(8:ℚ) / tN*V.H - sumZ 6 (fun x _ => if 4≤ x then 1 else 0)
 | 3=>(36:ℚ) / tN*V.H - (10*d) / tN*V.p 1 4 - sumZ 6 (fun x _ => if 4≤ x then 1 else 0)
 | 4=>(21*d) / tN*V.T - sumZ 4 (fun x _ => if 3≤ x then 1 else 0)
 | 5=>(d / 5)*vC V+(d / 6)*vw V - ((n / 5:Nat):ℚ)
 | 6=>vC V - ((5*(n / 5):Nat):ℚ) / d
 | 7=>vw V - ((6*(n / 6):Nat):ℚ) / d
 | 8=>V.p (-1) 3+V.p 1 3+V.p (-1) 4+V.p 1 4+V.p (-1) 5+
  (1 / 3:ℚ)*(V.p (-1) 2+V.p 1 2) - (n:ℚ) / d
 | 9=>((12 - n:Nat):ℚ)*V.H - d*V.p 1 4
 | 10=>(8:ℚ)*V.H+d*vE V - 8
 | 11=>d*V.p (-1) 2+27*V.H - 30
 | 12=>((n / 5:Nat):ℚ)*V.H+(d / 5)*vC V - ((n / 5:Nat):ℚ)
 | 13=>V.H - 1
 | 14=>3*(V.p (-1) 4 - V.p 1 4) - 2*V.T+V.p 1 3
 | 15=>V.H
 | 16=>vc.foldl (fun acc c=>acc+V.p c.1 c.2) 0 - 1
 | 17=>vc.foldl (fun acc c=>acc+(c.2.natAbs:ℚ)*V.p c.1 c.2) 0 - 2*(V.p 0 0+V.p 0 1)
 | 18=>d*(V.p 2 (-2)+V.p 2 0) - 1
 | 19=>
  let eta:Int:=if a1== 0 then 1 else 0
  [0,1,2].foldl (fun acc t=>
   (List.range (n / 2+1)).foldl (fun a r=>
    if v5 n a1 a2 t r then
     let top:=2*(r:Int) - (t:Int) - 2*eta
     let bot:=(r:Int) - eta - (if t== 2 then 1 else 0)
     a+((2^(2*r):Nat):ℚ) / (iComb top bot:ℚ)*V.x a1 a2 t r
    else a) acc) 0 - V.p a1 a2
 | 20=>sumF 0 a1 - (1 / 12 - medB / 4)*sumM2 0 a1 - (medB / 4)*V.p 0 a1
 | 21=>sumF 0 a1+(vA / 4)*sumM3 0 a1 - (1 / 12 - medB / 4)*sumM2 0 a1 - ((medB+vA) / 4)*V.p 0 a1
 | 22=>sumM2 0 a1 - V.p 0 a1
 | 23=>sumM3 0 a1+2*sumM2 0 a1 - ((3 - a1:Int):ℚ)*V.p 0 a1
 | 24=>sumF (-1) a1 - medB*V.p (-1) a1
 | 25=>sumF (-1) a1+vA*sumM2 (-1) a1 - (medB+vA)*V.p (-1) a1
 | 26=>sumM2 (-1) a1 - 3*V.p (-1) a1
 | 27=>sumFprop (-1) a1 - vI a1*V.p (-1) a1
 | 28=>
  (List.range (n / 2+1)).foldl (fun a r=>
   if v5 n (-1) a1 0 r then
    a+((2^(2*r):Nat):ℚ) / (iComb (2*(r:Int) - a1) (r:Int):ℚ)*V.x (-1) a1 0 r
   else a) 0 - V.p (-1) a1
 | 29=>sumF (-1) a1 - (9 / 64+vI a1)*V.p (-1) a1
 | 30=>sumM2 (-1) a1 - 2*V.p (-1) a1
 | 31=>sumEnd (-1) a1 - (9 / 64:ℚ)*V.p (-1) a1
 | 32=>sumM2 0 1*2 - V.p 0 1 - V.p 1 1 - 2 / d
 | 33=>V.T - V.p 1 2
 | 34=>2*V.T - 3*V.p (-1) 4+3*V.p 1 4
 | 35=>
  let j:=a1
  sumFprop (-1) j - (1 / (2^(j.toNat+2):ℚ))*V.p (-1) j+
   (1 / (2^(j.toNat+2):ℚ))*V.p 1 j - (if j== 2 then (1 / 16:ℚ)*V.T else 0)
 | 36=>
  let s:=a1.toNat
  V.U s+V.U (n - s) - V.rho+(Nat.choose n s:ℚ) / tN
 | 37=>let s:=a1.toNat;sumZ s (fun _ _ => 1) - V.U s
 | 38=>let s:=a1.toNat;sumZ s (fun x _ => ((x*(x - 1) / 2:Nat):ℚ)) - sumR 0 s
 | 39=>let s:=a1.toNat;sumZ s (fun x y=>((x*y:Nat):ℚ)) - sumR 1 s
 | 40=>let s:=a1.toNat;sumZ s (fun _ y=>((y*(y - 1) / 2:Nat):ℚ)) - sumR 2 s
 | 41=>
  let s:=a1.toNat;let h:=s - 2
  sumZ s (fun x _ => (x:ℚ)) - ((n*Nat.choose (n - 1) h:Nat):ℚ) / tN
 | 42=>
  let s:=a1.toNat;let h:=s - 2
  sumZ s (fun _ y=>(y:ℚ)) - (if h≥1 then ((n*Nat.choose (n - 1) (h - 1):Nat):ℚ) / tN else 0)
 | 43=>
  let s:=a1.toNat;let h:=s - 2
  (-V.U s)+V.U (s - 1)+sumV s (fun _ => 1)+(Nat.choose (n - 1) h:ℚ) / tN
 | 44=>
  let s:=a1.toNat;let h:=s - 2;let l:=n - (s - 1)
  (((n*Nat.choose (n - 1) h*l:Nat):ℚ) / tN)*V.q (s - 1) - sumV s (fun x=>((n*x:Nat):ℚ))
 | 45=>
  let k:=a1.toNat
  (-V.q k) - V.q (n - k) - sumE k false+1
 | 46=>
  let k:=a1.toNat
  (-((k - 1:Nat):ℚ))*V.q (k - 1)+((k - 1:Nat):ℚ)*V.q k+sumE k true
 | 47=>-V.H+(d / 6)*vw V
 | 48=>V.H - (V.hFix:ℚ)
 | _ => 0
def v4 (tid:Nat):Bool:=
 tid== 16 || tid== 17 || tid== 38 || tid== 39 || tid== 40 || tid== 41 || tid== 42 ||
 tid== 44 || tid== 47 || tid== 48
def vy (n hFix uWin:Nat) (r:Nat×Int×Int×Int):Bool:=
 let (tid,a1,a2,y):=r
 let aLo:=vq n uWin
 let bHi:=vr n
 let signOk:=v4 tid || 0≤ y
 let domOk:=
  match tid with
  | 0 | 1 | 2=>n== 10
  | 3=>n== 12
  | 4=>false
  | 5=>n≤13
  | 6 | 7 | 8 | 16 | 17 | 18 | 32 | 33 | 34=>true
  | 9=>10≤ n && n≤12
  | 10 | 11=>n== 10
  | 12=>n≤12
  | 13=>n≤14
  | 14=>n≤7
  | 15=>n≤9
  | 19=>(a1== -1 || a1== 0) && vp.contains (a1,a2)
  | 20 | 21 | 22 | 23=>a1== 0 || a1== 1
  | 24 | 25 | 26=>a1== -2 || (0≤ a1 && a1≤5)
  | 27 | 28=>1≤ a1 && a1≤5
  | 29 | 30 | 31=>(if tid== 30 then 3 else 2)≤ a1 && a1≤5
  | 35=>2≤ a1 && a1≤4
  | 36=>let s:=a1.toNat;aLo≤ s && s≤ bHi && s≤ n - s && n - s≤ bHi
  | 37 | 38 | 39 | 40 | 41 | 42=>let s:=a1.toNat;aLo≤ s && s≤ bHi
  | 43 | 44=>let s:=a1.toNat;aLo< s && s≤ bHi
  | 45=>let k:=a1.toNat;aLo≤ k && k≤ n / 2
  | 46=>let k:=a1.toNat;aLo< k && k≤ n - aLo
  | 47=>n≤14
  | 48=>n≤14 && hFix<2
  | _ => false
 signOk && domOk && a2== a2
def mF (V:MedVars):Prop:=
 (∀ m j,0≤ V.p m j∧V.p m j≤1)∧
 (0≤ V.T∧V.T≤1)∧
 (0≤ V.H∧(V.n≤14→ V.H≤1))∧
 (∀ m j t r,0≤ V.x m j t r∧V.x m j t r≤1)∧
 (0≤ V.rho∧V.rho≤((mN V.n - 1:Nat):ℚ) / (mN V.n:ℚ))∧
 (∀ s,0≤ V.U s∧V.U s≤1)∧
 (∀ s x y,0≤ V.Z s x y)∧
 (∀ s x,0≤ V.v s x)∧
 (∀ k,0≤ V.q k∧V.q k≤1)∧
 (∀ s,vq V.n V.uWin< s→ s≤ vr V.n→∀ x∈xV V.n s,
  (V.n:ℚ)*V.v s x≤
   (zL V.n s).foldl (fun acc p=>
    if p.1== x then
     acc+((V.n - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0):Nat):ℚ)*V.Z s p.1 p.2
    else acc) 0)∧
 (∀ tid a1 a2,vy V.n V.hFix V.uWin (tid,a1,a2,0)=true→
  if v4 tid then v2 V tid a1 a2=0 else v2 V tid a1 a2≤0)
lemma vo {M:ℕ} {A:Finset (ZMod M)} {s:ℕ} {z b:ZMod M} :
 b∈pL A s z↔b∈A∧∃ V∈(A.erase b).powersetCard (s - 2),2*b+ ∑ x∈V,x=z:=by
 classical simp only[pL,mf]
lemma vh {M:ℕ} {A:Finset (ZMod M)} {s:ℕ} {z b:ZMod M} :
 b∈tL A s z↔b∈A∧∃ V∈A.powersetCard (s - 2),b∈V∧2*b+ ∑ x∈V,x=z:=by
 classical simp only[tL,mf]
noncomputable def vb {M:ℕ} (A:Finset (ZMod M)) (t r:ℕ):ℕ:=
 A.offDiag.sum fun p=>#((fE A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=t)
noncomputable def zCount {M:ℕ} [NeZero M] (A:Finset (ZMod M)) (s x y:ℕ):ℕ:=
 ((lK A s).filter fun z=>#(pL A s z)=x∧#(tL A s z)=y).card
noncomputable def vl {M:ℕ} [NeZero M] (A:Finset (ZMod M)) (s x:ℕ):ℕ:=
 ((lK A s).filter fun z=>#(pL A s z)=x).sum fun z=>
  #(A.filter fun a=>¬ v8 A a s z)
noncomputable def v9 {M:ℕ} (A:Finset (ZMod M)) (k:ℕ):ℕ:=
 A.offDiag.sum fun p=>
  #((((A.erase p.1).erase p.2).powersetCard (k - 1)).filter fun V=>
   ¬ v8 A p.2 (k+1) (2*p.1+ ∑ x∈V,x))
lemma wE {M:ℕ} [NeZero M] (A:Finset (ZMod M)) (s:ℕ) :
 ((zL #A s).map fun p=>zCount A s p.1 p.2).sum≤#(lK A s):=by
 have a:(zL #A s).Nodup:=by
  unfold zL;dsimp only;split_ifs with h
  · simp
  · rw[List.nodup_flatMap]
    refine ⟨fun x hx=>List.Nodup.map (fun _ _ he=>by have:=congrArg Prod.snd he;omega) List.nodup_range,
     List.nodup_range.pairwise_of_forall_ne (fun x1 _ x2 _ hne=>fun p h1 h2=>by
      rcases List.mem_map.mp h1 with ⟨_,_,rfl⟩;rcases List.mem_map.mp h2 with ⟨_,_,he⟩;exact hne (congrArg Prod.fst he).symm)⟩
 rw[← List.sum_toFinset _ a];have b:((zL #A s).toFinset:Set (ℕ×ℕ)).PairwiseDisjoint
  (fun p=>(lK A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2):=
  fun p1 _ p2 _ hne=>dl.mpr fun z h1 h2=>
   hne (Prod.ext ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1)
    ((mf.mp h1).2.2.symm.trans (mf.mp h2).2.2))
 dsimp[zCount];rw[← card_biUnion b];exact clc (biUnion_subset.mpr fun _ _ => fsu _ _)
lemma wr {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A) {s:ℕ} (hs2:2≤ s) (hsn:s≤#A) :
 (lK A s).sum (fun z=>#(pL A s z))=#A*Nat.choose (#A - 1) (s - 2):=by
 let S:=A.sigma fun b=>(A.erase b).powersetCard (s - 2)
 have a:#S=#A*Nat.choose (#A - 1) (s - 2):=by
  rw[card_sigma,sum_congr rfl (fun b hb=>by rw[card_powersetCard,cem hb]),
   sct,smul_eq_mul]
 rw[← a];have c:(lK A s).sum (fun z=>#(pL A s z))=#((lK A s).sigma fun z=>pL A s z):=
  (card_sigma _ _).symm
 rw[c];refine (card_bij (fun (p:Σ _:ZMod M,Finset (ZMod M)) _ => (⟨2*p.1+ ∑ x∈p.2,x,p.1⟩:Σ _:ZMod M,ZMod M))
  (fun ⟨b,V⟩ hp=>by
   have ⟨hbA,hV⟩:=msg.mp hp;have d:=(qmp.mp hV).1.trans (es _ _);have ⟨hw,h2b,hws⟩:=vk hbA d
   rw[(qmp.mp hV).2,show s - 2+2=s by omega] at hw;exact msg.mpr ⟨mf.mpr ⟨mem_univ _,va b V,hw,⟨b,hbA,h2b⟩,hws⟩,
    vo.mpr ⟨hbA,V,hV,rfl⟩⟩)
  (fun ⟨b1,V1⟩ h1 ⟨b2,V2⟩ h2 heq=>by
   have e:b1=b2:=eq_of_heq (Sigma.mk.inj heq).2;have f:2*b1+ ∑ x∈V1,x=2*b2+ ∑ x∈V2,x:=(Sigma.mk.inj heq).1;subst e;have g:=qmp.mp (msg.mp h1).2;have h:=qmp.mp (msg.mp h2).2;have j:=vj hA (g.1.trans (es _ _)) (h.1.trans (es _ _))
    (g.2.trans h.2.symm) (by linear_combination f)
   subst j;rfl)
  (fun ⟨z,b⟩ hp=>by
   have hm:=vo.mp (msg.mp hp).2;rcases hm with ⟨hbA,V,hV,hz⟩
   exact ⟨⟨b,V⟩,msg.mpr ⟨hbA,hV⟩,by simp[hz]⟩)).symm
lemma wJ {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A) {s:ℕ} (hs2:2≤ s) (hsn:s≤#A) :
 (lK A s).sum (fun z=>#(tL A s z))=
  if 1≤ s - 2 then #A*Nat.choose (#A - 1) (s - 3) else 0:=by
 split_ifs with hh
 · let S:=A.sigma fun b=>(A.erase b).powersetCard (s - 3)
   have a:#S=#A*Nat.choose (#A - 1) (s - 3):=by
    rw[card_sigma,sum_congr rfl (fun b hb=>by rw[card_powersetCard,cem hb]),
     sct,smul_eq_mul]
   rw[← a,show (lK A s).sum (fun z=>#(tL A s z))=#((lK A s).sigma fun z=>tL A s z) from (card_sigma _ _).symm];refine (card_bij (fun (p:Σ _:ZMod M,Finset (ZMod M)) _ => (⟨2*p.1+ ∑ x∈insert p.1 p.2,x,p.1⟩:Σ _:ZMod M,ZMod M))
    (fun ⟨b,W⟩ hp=>by
     have ⟨hbA,hW⟩:=msg.mp hp;have ⟨hWE,hWc⟩:=qmp.mp hW;have c:b∉W:=fun h=>(me.mp (hWE h)).1 rfl;have hV:insert b W∈A.powersetCard (s - 2):=qmp.mpr
      ⟨is2 hbA (hWE.trans (es _ _)),by rw[cin c,hWc];omega⟩
     have ⟨hw,h2b,hws⟩:=vk hbA (qmp.mp hV).1
     rw[(qmp.mp hV).2,show s - 2+2=s by omega] at hw;exact msg.mpr ⟨mf.mpr ⟨mem_univ _,va b (insert b W),hw,⟨b,hbA,h2b⟩,hws⟩,
      vh.mpr ⟨hbA,insert b W,hV,mem_insert_self b W,rfl⟩⟩)
    (fun ⟨b1,W1⟩ h1 ⟨b2,W2⟩ h2 heq=>by
     have d:b1=b2:=eq_of_heq (Sigma.mk.inj heq).2;have e:2*b1+ ∑ x∈insert b1 W1,x=2*b2+ ∑ x∈insert b2 W2,x:=(Sigma.mk.inj heq).1;subst d;have ⟨hW1E,hW1c⟩:=qmp.mp (msg.mp h1).2;have ⟨hW2E,hW2c⟩:=qmp.mp (msg.mp h2).2;have f:b1∉W1:=fun h=>(me.mp (hW1E h)).1 rfl;have g:b1∉W2:=fun h=>(me.mp (hW2E h)).1 rfl;have j:=vj hA (is2 (msg.mp h1).1 (hW1E.trans (es _ _)))
      (is2 (msg.mp h1).1 (hW2E.trans (es _ _)))
      (by rw[cin f,cin g,hW1c,hW2c])
      (by linear_combination e)
     have k:W1=W2:=by
      have:=congrArg (fun T=>T.erase b1) j
      rwa [erase_insert f,erase_insert g] at this
     subst k;rfl)
    (fun ⟨z,b⟩ hp=>by
     rcases vh.mp (msg.mp hp).2 with ⟨hbA,V,hV,hbV,hz⟩;have ⟨hVA,hVc⟩:=qmp.mp hV;refine ⟨⟨b,V.erase b⟩,msg.mpr ⟨hbA,qmp.mpr
      ⟨erase_subset_erase b hVA,by rw[cem hbV,hVc];omega⟩⟩,
      by simp[insert_erase hbV,hz]⟩)).symm
 · refine sum_eq_zero fun z _ => cez.mpr (eq_empty_iff_forall_notMem.mpr fun b hb=>?_)
   rcases vh.mp hb with ⟨_,V,hV,hbV,_⟩;have l:=cp.mpr ⟨b,hbV⟩;rw[(qmp.mp hV).2] at l;omega
lemma vM {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {s:ℕ} (hs2:2≤ s) (hsn:s≤#A)
 {z:ZMod M} (hpos:0<#(pL A s z)+#(tL A s z)) :
 (#(pL A s z),#(tL A s z))∈zL #A s:=by
 set x:=#(pL A s z);set y:=#(tL A s z)
 have c:Disjoint (pL A s z) (tL A s z):=dl.mpr fun b hp ht=>by
  rcases vo.mp hp with ⟨_,V,hV,hz⟩;rcases vh.mp ht with ⟨_,W,hW,hbW,hzw⟩;have d:=vj hA ((qmp.mp hV).1.trans (es _ _))
   (qmp.mp hW).1 (by rw[(qmp.mp hV).2,(qmp.mp hW).2])
   (by linear_combination hz - hzw)
  exact (me.mp ((qmp.mp hV).1 (d ▸ hbW))).1 rfl
 have hxy_le:x+y≤#A:=by
  rw[← cud c];refine clc fun b hb=>?_;rcases mu.mp hb with h | h
  · exact (vo.mp h).1
  · exact (vh.mp h).1
 unfold zL;dsimp only;by_cases k:s - 2=0
 · rw[if_pos (by simp[k])]
   have e:y=0:=cez.mpr (eq_empty_iff_forall_notMem.mpr fun b hb=>by
    have ⟨_,V,hV,hbV,_⟩:=vh.mp hb
    have:=cp.mpr ⟨b,hbV⟩;rw[(qmp.mp hV).2,k] at this;omega)
   have hx_le1:x≤1:=card_le_one.mpr fun b1 h1 b2 h2=>by
    have ⟨hb1A,V1,hV1,hz1⟩:=vo.mp h1;have ⟨hb2A,V2,hV2,hz2⟩:=vo.mp h2
    have f:V1=∅:=cez.mp (by rw[(qmp.mp hV1).2,k])
    have g:V2=∅:=cez.mp (by rw[(qmp.mp hV2).2,k])
    rw[f,sum_empty,add_zero] at hz1;rw[g,sum_empty,add_zero] at hz2;exact hinj hb1A hb2A (hz1.trans hz2.symm)
   have:x=1:=by omega
   simp[this,e]
 · rw[if_neg (by simp[k])]
   have hx_le_l:x≤#A - (s - 1):=by
    by_cases hx2:x<2
    · omega
    · have hu:=w4 hA hinj hs2 (by omega:1≤ x)
      have hleA:#(A.filter fun a=>v8 A a s z)≤#A:=clc (fsu _ _)
      have j:2≤ x+y:=by omega
      rw[if_pos j] at hu;omega
   refine List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩;by_cases l:x=0
   · refine ⟨y - 1,List.mem_range.mpr (by simp[l];omega),by simp[l];omega⟩
   · refine ⟨y,List.mem_range.mpr (by simp[l];omega),by simp[l]⟩
lemma w6 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {s:ℕ} (hs2:2≤ s) (hsn:s≤#A) :
 ((zL #A s).map fun p=>(p.1:ℕ)*zCount A s p.1 p.2).sum=#A*Nat.choose (#A - 1) (s - 2)∧
 ((zL #A s).map fun p=>(p.2:ℕ)*zCount A s p.1 p.2).sum=
  (if 1≤ s - 2 then #A*Nat.choose (#A - 1) (s - 3) else 0):=by
 have a:(zL #A s).Nodup:=by
  unfold zL;dsimp only;split_ifs with h
  · simp
  · rw[List.nodup_flatMap]
    refine ⟨fun x _ => List.Nodup.map (fun _ _ he=>by have:=congrArg Prod.snd he;omega) List.nodup_range,
     List.nodup_range.pairwise_of_forall_ne (fun x1 _ x2 _ hne=>fun p h1 h2=>by
      rcases List.mem_map.mp h1 with ⟨_,_,rfl⟩;rcases List.mem_map.mp h2 with ⟨_,_,he⟩;exact hne (congrArg Prod.fst he).symm)⟩
 have b:∀ (f:ℕ×ℕ→ℕ),f (0,0)=0→
  ((zL #A s).map fun p=>f p*zCount A s p.1 p.2).sum=
  (lK A s).sum (fun z=>f (#(pL A s z),#(tL A s z))):=fun f hf0=>by
  rw[← List.sum_toFinset _ a];have c:((zL #A s).toFinset:Set (ℕ×ℕ)).PairwiseDisjoint
   (fun p=>(lK A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2):=
   fun p1 _ p2 _ hne=>dl.mpr fun z h1 h2=>
    hne (Prod.ext ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1)
     ((mf.mp h1).2.2.symm.trans (mf.mp h2).2.2))
  calc ((zL #A s).toFinset).sum (fun p=>f p*zCount A s p.1 p.2)
      =((zL #A s).toFinset).sum (fun p=>((lK A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2).sum
          fun z=>f (#(pL A s z),#(tL A s z))):=sum_congr rfl fun p _ => by
        rw[sum_congr rfl (fun z hz=>by rw[(mf.mp hz).2.1,(mf.mp hz).2.2]),
            sct,smul_eq_mul,mul_comm];rfl
    _ = (((zL #A s).toFinset).biUnion fun p=>(lK A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2).sum
          (fun z=>f (#(pL A s z),#(tL A s z))):=(sum_biUnion c).symm
    _ = (lK A s).sum (fun z=>f (#(pL A s z),#(tL A s z))):=by
        refine sum_subset (biUnion_subset.mpr fun _ _ => fsu _ _) fun z hz hnot=>?_;by_cases d:0<#(pL A s z)+#(tL A s z)
        · exfalso;apply hnot;exact mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (vM hA hinj hs2 hsn d),mf.mpr ⟨hz,rfl,rfl⟩⟩
        · have h0:(#(pL A s z),#(tL A s z))=(0,0):=Prod.ext (by omega) (by omega)
          rw[h0,hf0]
 exact ⟨(b Prod.fst rfl).trans (wr hA hs2 hsn),
  (b Prod.snd rfl).trans (wJ hA hs2 hsn)⟩
lemma wn {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {s:ℕ} (hs2:2≤ s) (hsn:s≤#A)
 (i:ℕ) (hi:i≤2) :
 let fi (x y:ℕ):ℕ:=if i=0 then x*(x - 1) / 2 else if i=1 then x*y else y*(y - 1) / 2
 2*((zL #A s).map fun p=>fi p.1 p.2*zCount A s p.1 p.2).sum=
  (([0,1,2]:List ℕ).map fun t=>
   ((List.range (#A / 2+1)).map fun r=>
    if 1≤ r∧2*r+2 - t≤#A then
     vb A t r*iComb (2 - (t:Int)) ((i:Int) - (t:Int))*
     iComb ((#A:Int) - 2 - 2*(r:Int)+(t:Int)) ((s - 2:Int) - (r:Int) - (i:Int)+(t:Int))
    else 0).sum).sum:=by
 intro fi
 have c:(zL #A s).Nodup:=by
  unfold zL;dsimp only;split_ifs with h
  · simp
  · rw[List.nodup_flatMap]
    refine ⟨fun x _ => List.Nodup.map (fun _ _ he=>by have:=congrArg Prod.snd he;omega) List.nodup_range,
     List.nodup_range.pairwise_of_forall_ne (fun x1 _ x2 _ hne=>fun p h1 h2=>by
      rcases List.mem_map.mp h1 with ⟨_,_,rfl⟩;rcases List.mem_map.mp h2 with ⟨_,_,he⟩;exact hne (congrArg Prod.fst he).symm)⟩
 have d:fi 0 0=0:=by dsimp[fi];split_ifs <;> simp
 have e:2*((zL #A s).map fun p=>fi p.1 p.2*zCount A s p.1 p.2).sum=
  (lK A s).sum fun z=>
   if i=0 then #(pL A s z)*(#(pL A s z) - 1)
   else if i=1 then 2*(#(pL A s z)*#(tL A s z))
   else #(tL A s z)*(#(tL A s z) - 1):=by
  rw[← List.sum_toFinset _ c];have j:((zL #A s).toFinset:Set (ℕ×ℕ)).PairwiseDisjoint
   (fun p=>(lK A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2):=
   fun p1 _ p2 _ hne=>dl.mpr fun z h1 h2=>
    hne (Prod.ext ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1)
     ((mf.mp h1).2.2.symm.trans (mf.mp h2).2.2))
  have l:((zL #A s).toFinset).sum (fun p=>fi p.1 p.2*zCount A s p.1 p.2)=
   (lK A s).sum (fun z=>fi #(pL A s z) #(tL A s z)):=by
   calc _ = ((zL #A s).toFinset).sum (fun p=>((lK A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2).sum
           fun z=>fi #(pL A s z) #(tL A s z)):=sum_congr rfl fun p _ => by
         rw[sum_congr rfl (fun z hz=>by rw[(mf.mp hz).2.1,(mf.mp hz).2.2]),
             sct,smul_eq_mul,mul_comm];rfl
     _ = (((zL #A s).toFinset).biUnion fun p=>(lK A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2).sum
           (fun z=>fi #(pL A s z) #(tL A s z)):=(sum_biUnion j).symm
     _ = _:=sum_subset (biUnion_subset.mpr fun _ _ => fsu _ _) fun z hz hnot=>by
         by_cases hpos:0<#(pL A s z)+#(tL A s z)
         · exfalso;apply hnot;exact mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (vM hA hinj hs2 hsn hpos),mf.mpr ⟨hz,rfl,rfl⟩⟩
         · rw[show #(pL A s z)=0 by omega,show #(tL A s z)=0 by omega,d]
  rw[l,mul_sum];refine sum_congr rfl fun z _ => ?_
  have n:∀ k:ℕ,2*(k*(k - 1) / 2)=k*(k - 1):=fun k=>by
   have:=Nat.even_mul_pred_self k;rw[even_iff_two_dvd] at this;exact Nat.mul_div_cancel' this
  dsimp[fi];split_ifs <;> [exact n _;ring;exact n _]
 let isP (b:ZMod M) (z:ZMod M):Prop:=b∈pL A s z
 let isT (b:ZMod M) (z:ZMod M):Prop:=b∈tL A s z
 let okPair (z:ZMod M) (p:ZMod M×ZMod M):Prop:=
  if i=0 then isP p.1 z∧isP p.2 z
  else if i=1 then (isP p.1 z∧isT p.2 z)∨(isT p.1 z∧isP p.2 z)
  else isT p.1 z∧isT p.2 z
 have o:∀ z:ZMod M,Disjoint (pL A s z) (tL A s z):=fun z=>
  dl.mpr fun b hp ht=>by
   rcases vo.mp hp with ⟨_,V,hV,hz⟩;rcases vh.mp ht with ⟨_,W,hW,hbW,hzw⟩;have v:=vj hA ((qmp.mp hV).1.trans (es _ _))
    (qmp.mp hW).1 (by rw[(qmp.mp hV).2,(qmp.mp hW).2])
    (by linear_combination hz - hzw)
   exact (me.mp ((qmp.mp hV).1 (v ▸ hbW))).1 rfl
 have w:2*((zL #A s).map fun p=>fi p.1 p.2*zCount A s p.1 p.2).sum=
  #((lK A s).sigma fun z=>A.offDiag.filter fun p=>okPair z p):=by
  rw[e,card_sigma];refine sum_congr rfl fun z _ => ?_
  set P:=pL A s z;set T:=tL A s z
  have hc:P⊆A:=fun b hb=>(vo.mp hb).1;have hg:T⊆A:=fun b hb=>(vh.mp hb).1;have hh:=o z
  have hj:i=0∨i=1∨i=2:=by omega
  rcases hj with rfl | rfl | rfl
  · simp only[itt,okPair,isP]
    have:A.offDiag.filter (fun p=>p.1∈P∧p.2∈P)=P.offDiag:=by
     ext ⟨b,a⟩;simp only[mf,mo];exact ⟨fun ⟨⟨_,_,h⟩,hb,ha⟩=>⟨hb,ha,h⟩,fun ⟨hb,ha,h⟩=>⟨⟨hc hb,hc ha,h⟩,hb,ha⟩⟩
    rw[this,offDiag_card];change #P*(#P - 1)=#P*#P - #P;cases #P with | zero=>simp | succ m=>simp[Nat.mul_succ]
  · simp only[show ¬(1=0) by decide,itf,itt,okPair,isP,isT]
    have:A.offDiag.filter (fun p=>(p.1∈P∧p.2∈T)∨(p.1∈T∧p.2∈P))=(P×ˢ T)∪(T×ˢ P):=by
     ext ⟨b,a⟩;simp only[mf,mo,mu,mem_product];constructor
     · rintro ⟨_,h | h⟩;exact oL h;exact oR h
     · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
       · exact ⟨⟨hc h1,hg h2,fun h=>dl.mp hh h1 (h ▸ h2)⟩,oL ⟨h1,h2⟩⟩
       · exact ⟨⟨hg h1,hc h2,fun h=>dl.mp hh h2 (h ▸ h1)⟩,oR ⟨h1,h2⟩⟩
    rw[this,cud (dl.mpr fun ⟨b,_⟩ h1 h2=>dl.mp hh (mem_product.mp h1).1 (mem_product.mp h2).1),
     card_product,card_product];ring
  · simp only[show ¬(2=0) by decide,show ¬(2=1) by decide,itf,okPair,isT]
    have:A.offDiag.filter (fun p=>p.1∈T∧p.2∈T)=T.offDiag:=by
     ext ⟨b,a⟩;simp only[mf,mo];exact ⟨fun ⟨⟨_,_,h⟩,hb,ha⟩=>⟨hb,ha,h⟩,fun ⟨hb,ha,h⟩=>⟨⟨hg hb,hg ha,h⟩,hb,ha⟩⟩
    rw[this,offDiag_card];change #T*(#T - 1)=#T*#T - #T;cases #T with | zero=>simp | succ m=>simp[Nat.mul_succ]
 let validC (p:ZMod M×ZMod M) (row:SRow (ZMod M)):Finset (Finset (ZMod M)):=
  let b:=p.1;let a:=p.2
  let pool:=A\(row.1∪row.2)
  if #row.1≤ s - 2 then
   (pool.powersetCard (s - 2 - #row.1)).filter fun C=>
    let m_in:=(if b∈C∨b∈row.1 then 1 else 0)+(if a∈C∨a∈row.2 then 1 else 0)
    m_in=i
  else ∅
 have hk:∀ (p:ZMod M×ZMod M) (row:SRow (ZMod M)),p∈A.offDiag→ row∈fE A p.1 p.2→
  #(validC p row)=
   iComb (2 - (eT p.1 p.2 row:Int)) ((i:Int) - (eT p.1 p.2 row:Int))*
   iComb ((#A:Int) - 2 - 2*(#row.1:Int)+(eT p.1 p.2 row:Int))
    ((s - 2:Int) - (#row.1:Int) - (i:Int)+(eT p.1 p.2 row:Int)):=by
  intro ⟨b,a⟩ row hp hrow;have ⟨hbA,haA,hba⟩:=mo.mp hp;have br:=(v7 hA hinj hbA haA hba).1 row hrow;have ⟨hb_nQ,ha_nP⟩:=vg hA hbA haA hba hrow
  set t:=eT b a row;set r:=#row.1
  set U:=({b,a}:Finset (ZMod M))\(row.1∪row.2)
  set R:=A\(row.1∪row.2∪{b,a})
  have hl:#({b,a}∩(row.1∪row.2))=t:=by
   dsimp[t];unfold eT
   have hv:{b,a}∩(row.1∪row.2)=(if b∈row.1 then {b} else ∅)∪(if a∈row.2 then {a} else ∅):=by
    ext x;constructor
    · intro hx;have ⟨h1,h2⟩:=mem_inter.mp hx
      simp only[mn,ms] at h1;rcases h1 with hxb | hxa
      · subst hxb;have hy:x∈row.1:=(mu.mp h2).resolve_right hb_nQ
        exact mem_union_left _ (by rw[if_pos hy];exact ms2 x)
      · subst hxa;have ha2:x∈row.2:=(mu.mp h2).resolve_left ha_nP
        exact mem_union_right _ (by rw[if_pos ha2];exact ms2 x)
    · intro hx;rcases mu.mp hx with h | h
      · by_cases hy:b∈row.1
        · rw[if_pos hy] at h;rw[ms.mp h];exact mem_inter.mpr ⟨by simp,mem_union_left _ hy⟩
        · rw[if_neg hy] at h;exact absurd h (notMem_empty _)
      · by_cases ha2:a∈row.2
        · rw[if_pos ha2] at h;rw[ms.mp h];exact mem_inter.mpr ⟨by simp,mem_union_right _ ha2⟩
        · rw[if_neg ha2] at h;exact absurd h (notMem_empty _)
   rw[hv,cud (by
    by_cases hy:b∈row.1 <;> by_cases ha2:a∈row.2 <;> simp[hy,ha2,hba])]
   by_cases hy:b∈row.1 <;> by_cases ha2:a∈row.2 <;> simp[hy,ha2]
  have hUc:#U=2 - t:=by
   have hiu:=card_sdiff_add_card_inter ({b,a}:Finset (ZMod M)) (row.1∪row.2);have ht2:t≤2:=br.2.2.2.2.2.2.1;change #U+#({b,a}∩(row.1∪row.2))=#({b,a}:Finset (ZMod M)) at hiu;rw[card_pair hba,hl] at hiu;omega
  have hRc:#R=#A - (2*r+2 - t):=by
   have hv:row.1∪row.2∪{b,a}⊆A:=union_subset (union_subset br.1 br.2.1) (fun x hx=>by simp at hx;rcases hx with rfl | rfl <;> assumption)
   have hsd:=csa hv;change #R+#(row.1∪row.2∪{b,a})=#A at hsd;have hiu:=card_union_add_card_inter (row.1∪row.2) {b,a};have hu1:=cud br.2.2.1;have ht2:t≤2:=br.2.2.2.2.2.2.1;rw[inter_comm,hl,card_pair hba,hu1,← br.2.2.2.2.1] at hiu;omega
  have hah:Disjoint U R:=dl.mpr fun x hx1 hx2=>(msd.mp hx2).2 (mem_union_right _ (msd.mp hx1).1)
  have haj:A\(row.1∪row.2)=U∪R:=by
   ext x;simp only[U,R,msd,mu];constructor
   · rintro ⟨hxA,hxn⟩;by_cases hdw:x∈({b,a}:Finset (ZMod M));left;exact ⟨hdw,hxn⟩;right;exact ⟨hxA,by tauto⟩
   · rintro (⟨hdw,hxn⟩ | ⟨hxA,hxn⟩)
     · exact ⟨by simp only[mn,ms] at hdw;rcases hdw with rfl | rfl <;> assumption,hxn⟩
     · exact ⟨hxA,fun h=>hxn (oL h)⟩
  have hak:∀ C1⊆U,
   (if b∈C1∨b∈row.1 then 1 else 0)+(if a∈C1∨a∈row.2 then 1 else 0)=t+#C1:=fun C1 h1U=>by
   have hnb:¬(b∈C1∧b∈row.1):=fun ⟨h1,h2⟩=>(msd.mp (h1U h1)).2 (mem_union_left _ h2);have hna:¬(a∈C1∧a∈row.2):=fun ⟨h1,h2⟩=>(msd.mp (h1U h1)).2 (mem_union_right _ h2)
   have hap:C1=(if b∈C1 then {b} else ∅)∪(if a∈C1 then {a} else ∅):=by
    ext x;constructor
    · intro hx;have h:=(msd.mp (h1U hx)).1;simp only[mn,ms] at h
      rcases h with rfl | rfl
      · exact mem_union_left _ (by simp[hx])
      · exact mem_union_right _ (by simp[hx])
    · intro hx;rcases mu.mp hx with h | h
      · by_cases h':b∈C1
        · rw[if_pos h'] at h;rw[ms.mp h];exact h'
        · rw[if_neg h'] at h;exact absurd h (notMem_empty _)
      · by_cases h':a∈C1
        · rw[if_pos h'] at h;rw[ms.mp h];exact h'
        · rw[if_neg h'] at h;exact absurd h (notMem_empty _)
   have haq:#C1=(if b∈C1 then 1 else 0)+(if a∈C1 then 1 else 0):=by
    conv_lhs=>rw[hap]
    rw[cud (by by_cases h1:b∈C1 <;> by_cases h3:a∈C1 <;> simp[h1,h3,hba])]
    by_cases h1:b∈C1 <;> by_cases h3:a∈C1 <;> simp[h1,h3]
   dsimp[t];unfold eT;rw[haq];by_cases h1:b∈C1 <;> by_cases h2:b∈row.1 <;> by_cases h3:a∈C1 <;> by_cases h4:a∈row.2
   all_goals try exact absurd ⟨‹b∈C1›,‹b∈row.1›⟩ hnb
   all_goals try exact absurd ⟨‹a∈C1›,‹a∈row.2›⟩ hna
   all_goals simp[h1,h2,h3,h4]
   all_goals omega
  have ht_le2:t≤2:=br.2.2.2.2.2.2.1;by_cases hdx:t≤ i∧r+(i - t)≤ s - 2∧(s - 2) - r - (i - t)≤#R
  · have har:#row.1≤ s - 2:=by dsimp[r] at hdx;omega
    have hbij:#(validC (b,a) row)=#(U.powersetCard (i - t)×ˢ R.powersetCard (s - 2 - r - (i - t))):=by
     dsimp only[validC];rw[if_pos har];exact (card_bij (fun (q:Finset (ZMod M)×Finset (ZMod M)) _ => q.1∪q.2)
      (fun ⟨C1,C2⟩ hq=>by
       have ⟨h1,h2⟩:=mem_product.mp hq;have ⟨h1U,h1c⟩:=qmp.mp h1;have ⟨h2R,h2c⟩:=qmp.mp h2;have hd:=hah.mono h1U h2R;refine mf.mpr ⟨qmp.mpr
        ⟨by rw[haj];exact union_subset (h1U.trans subset_union_left) (h2R.trans subset_union_right),
         by rw[cud hd,h1c,h2c];omega⟩,?_⟩
       have hat:b∉C2:=fun h=>(msd.mp (h2R h)).2 (mem_union_right _ (by simp))
       have hau:a∉C2:=fun h=>(msd.mp (h2R h)).2 (mem_union_right _ (by simp))
       change (if b∈C1∪C2∨b∈row.1 then 1 else 0)+(if a∈C1∪C2∨a∈row.2 then 1 else 0)=i;simp only[mu,hat,hau,or_false];rw[hak C1 h1U,h1c];omega)
      (fun ⟨C1,C2⟩ h1 ⟨D1,D2⟩ h2 heq=>by
       have h1U:=(qmp.mp (mem_product.mp h1).1).1;have h1R:=(qmp.mp (mem_product.mp h1).2).1;have h2U:=(qmp.mp (mem_product.mp h2).1).1;have h2R:=(qmp.mp (mem_product.mp h2).2).1;exact Prod.ext
        (by ext x;constructor;intro hx;rcases mu.mp (heq ▸ mem_union_left C2 hx) with h | h;exact h;exact absurd (h2R h) (dl.mp hah (h1U hx));intro hx;rcases mu.mp (heq.symm ▸ mem_union_left D2 hx) with h | h;exact h;exact absurd (h1R h) (dl.mp hah (h2U hx)))
        (by ext x;constructor;intro hx;rcases mu.mp (heq ▸ mem_union_right C1 hx) with h | h;exact absurd (h2U h) (disjoint_right.mp hah (h1R hx));exact h;intro hx;rcases mu.mp (heq.symm ▸ mem_union_right D1 hx) with h | h;exact absurd (h1U h) (disjoint_right.mp hah (h2R hx));exact h))
      (fun C hC=>by
       have ⟨hCp,hm⟩:=mf.mp hC;have ⟨hCsub,hCc⟩:=qmp.mp hCp
       let C1:=C∩U;let C2:=C∩R
       have hbb:C1∪C2=C:=by
        ext x;simp only[C1,C2,mu,mem_inter];constructor
        · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
        · intro hx;rcases mu.mp (haj ▸ hCsub hx) with h1 | h2;left;exact ⟨hx,h1⟩;right;exact ⟨hx,h2⟩
       have hbi:(b∈C∨b∈row.1)↔(b∈C1∨b∈row.1):=by
        simp only[C1,mem_inter,U,msd,mu,mn,ms,true_or,true_and]
        constructor;rintro (h | h);by_cases hy:b∈row.1;right;exact hy;left;exact ⟨h,by simp[hy,hb_nQ]⟩;right;exact h;rintro (⟨h,_⟩ | h);left;exact h;right;exact h
       have hai:(a∈C∨a∈row.2)↔(a∈C1∨a∈row.2):=by
        simp only[C1,mem_inter,U,msd,mu,mn,ms,or_true,true_and]
        constructor;rintro (h | h);by_cases ha2:a∈row.2;right;exact ha2;left;exact ⟨h,by simp[ha_nP,ha2]⟩;right;exact h;rintro (⟨h,_⟩ | h);left;exact h;right;exact h
       have haq:#C1=i - t:=by
        change (if b∈C∨b∈row.1 then 1 else 0)+(if a∈C∨a∈row.2 then 1 else 0)=i at hm
        have hbe:(if b∈C∨b∈row.1 then (1:ℕ) else 0)=if b∈C1∨b∈row.1 then 1 else 0:=by congr 1;exact propext hbi
        have hbf:(if a∈C∨a∈row.2 then (1:ℕ) else 0)=if a∈C1∨a∈row.2 then 1 else 0:=by congr 1;exact propext hai
        rw[hbe,hbf,hak C1 inter_subset_right] at hm;omega
       have hbg:#C2=s - 2 - r - (i - t):=by
        have hdis:=cud (hah.mono inter_subset_right inter_subset_right:Disjoint C1 C2);rw[hbb,hCc,haq] at hdis;omega
       exact ⟨(C1,C2),mem_product.mpr ⟨qmp.mpr ⟨inter_subset_right,haq⟩,qmp.mpr ⟨inter_subset_right,hbg⟩⟩,hbb⟩)).symm
    rw[hbij,card_product,card_powersetCard,card_powersetCard,hUc,hRc];unfold iComb
    have h1:¬(((2:Int) - (t:Int))<0 || ((i:Int) - (t:Int))<0 || ((i:Int) - (t:Int))>(2:Int) - (t:Int))=true:=by
     simp only[qbot,dq,not_or];omega
    have h2:¬(((#A:Int) - 2 - 2*(r:Int)+(t:Int))<0 ||
     ((s - 2:Int) - (r:Int) - (i:Int)+(t:Int))<0 ||
     ((s - 2:Int) - (r:Int) - (i:Int)+(t:Int))>(#A:Int) - 2 - 2*(r:Int)+(t:Int))=true:=by
     simp only[qbot,dq,not_or];omega
    simp only[h1,h2,itf];congr 1
    · congr 1 <;> omega
    · congr 1 <;> omega
  ·
   have hbj:validC (b,a) row=∅:=eq_empty_iff_forall_notMem.mpr fun C hC=>by
    dsimp only[validC] at hC;by_cases har:#row.1≤ s - 2
    · rw[if_pos har] at hC;have ⟨hCp,hm⟩:=mf.mp hC;have ⟨hCsub,hCc⟩:=qmp.mp hCp
      let C1:=C∩U;let C2:=C∩R
      have hbk:C1⊆U:=inter_subset_right;have hbl:C2⊆R:=inter_subset_right
      have hbb:C1∪C2=C:=by
       ext x;simp only[C1,C2,mu,mem_inter];constructor
       · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
       · intro hx;rcases mu.mp (haj ▸ hCsub hx) with h1 | h2;left;exact ⟨hx,h1⟩;right;exact ⟨hx,h2⟩
      have hbi:(b∈C∨b∈row.1)↔(b∈C1∨b∈row.1):=by
       simp only[C1,mem_inter,U,msd,mu,mn,ms,true_or,true_and]
       constructor;rintro (h | h);by_cases hy:b∈row.1;right;exact hy;left;exact ⟨h,by simp[hy,hb_nQ]⟩;right;exact h;rintro (⟨h,_⟩ | h);left;exact h;right;exact h
      have hai:(a∈C∨a∈row.2)↔(a∈C1∨a∈row.2):=by
       simp only[C1,mem_inter,U,msd,mu,mn,ms,or_true,true_and]
       constructor;rintro (h | h);by_cases ha2:a∈row.2;right;exact ha2;left;exact ⟨h,by simp[ha_nP,ha2]⟩;right;exact h;rintro (⟨h,_⟩ | h);left;exact h;right;exact h
      change (if b∈C∨b∈row.1 then 1 else 0)+(if a∈C∨a∈row.2 then 1 else 0)=i at hm
      have hbe:(if b∈C∨b∈row.1 then (1:ℕ) else 0)=if b∈C1∨b∈row.1 then 1 else 0:=by congr 1;exact propext hbi
      have hbf:(if a∈C∨a∈row.2 then (1:ℕ) else 0)=if a∈C1∨a∈row.2 then 1 else 0:=by congr 1;exact propext hai
      rw[hbe,hbf,hak C1 hbk] at hm
      have hbg:#C1+#C2=#C:=by rw[← cud (hah.mono hbk hbl),hbb]
      have hC2le:#C2≤#R:=clc hbl;by_cases hti:t≤ i
      · have hC1_le:#C1≤#U:=clc hbk;omega
      · omega
    · rw[if_neg har] at hC;exact absurd hC (notMem_empty _)
   rw[hbj,card_empty];unfold iComb;by_cases ht1:t≤ i
   · have h2:(((#A:Int) - 2 - 2*(r:Int)+(t:Int))<0 ||
      ((s - 2:Int) - (r:Int) - (i:Int)+(t:Int))<0 ||
      ((s - 2:Int) - (r:Int) - (i:Int)+(t:Int))>(#A:Int) - 2 - 2*(r:Int)+(t:Int))=true:=by
      simp only[qbot,dq];omega
     rw[if_pos h2,mul_zero]
   · have h1:(((2:Int) - (t:Int))<0 || ((i:Int) - (t:Int))<0 || ((i:Int) - (t:Int))>(2:Int) - (t:Int))=true:=by
      simp only[qbot,dq];omega
     rw[if_pos h1,zero_mul]
 have hbo :
  (([0,1,2]:List ℕ).map fun t=>
   ((List.range (#A / 2+1)).map fun r=>
    if 1≤ r∧2*r+2 - t≤#A then
     vb A t r*iComb (2 - (t:Int)) ((i:Int) - (t:Int))*
     iComb ((#A:Int) - 2 - 2*(r:Int)+(t:Int)) ((s - 2:Int) - (r:Int) - (i:Int)+(t:Int))
    else 0).sum).sum=
  #(A.offDiag.sigma fun p=>(fE A p.1 p.2).sigma fun row=>validC p row):=by
  rw[card_sigma];have hbp:∀ p∈A.offDiag,((fE A p.1 p.2).sigma fun row=>validC p row).card=
   (([0,1,2]:List ℕ).map fun t=>
    ((List.range (#A / 2+1)).map fun r=>
     if 1≤ r∧2*r+2 - t≤#A then
      #((fE A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=t)*
      iComb (2 - (t:Int)) ((i:Int) - (t:Int))*
      iComb ((#A:Int) - 2 - 2*(r:Int)+(t:Int)) ((s - 2:Int) - (r:Int) - (i:Int)+(t:Int))
     else 0).sum).sum:=fun p hp=>by
   have ⟨hbA,haA,hba⟩:=mo.mp hp;rw[card_sigma,sum_congr rfl (fun row hrow=>hk p row hp hrow)]
   let f_rt (t r:ℕ):=iComb (2 - (t:Int)) ((i:Int) - (t:Int))*
    iComb ((#A:Int) - 2 - 2*(r:Int)+(t:Int)) ((s - 2:Int) - (r:Int) - (i:Int)+(t:Int))
   have hbq:fE A p.1 p.2=([0,1,2]:List ℕ).toFinset.biUnion fun t=>
    (List.range (#A / 2+1)).toFinset.biUnion fun r=>
     (fE A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=t:=by
    ext row;simp only[mem_biUnion,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false,
     List.mem_range,mf];constructor
    · intro hr;have br:=(v7 hA hinj hbA haA hba).1 row hr
      refine ⟨eT p.1 p.2 row,by have:=br.2.2.2.2.2.2.1;omega,#row.1,by have:=br.2.2.2.2.2.2.2;omega,hr,rfl,rfl⟩
    · rintro ⟨_,_,_,_,hr,_,_⟩;exact hr
   conv_lhs=>rw[hbq]
   rw[sum_biUnion (fun t1 _ t2 _ hne=>dl.mpr fun row h1 h2=>by
    rcases mem_biUnion.mp h1 with ⟨_,_,hf1⟩;rcases mem_biUnion.mp h2 with ⟨_,_,hf2⟩;exact hne ((mf.mp hf1).2.2.symm.trans (mf.mp hf2).2.2))]
   have hbr:∀ L:List ℕ,L.Nodup→∀ g:ℕ→ℕ,L.toFinset.sum g=(L.map g).sum:=fun L hnd' g=>List.sum_toFinset g hnd'
   rw[hbr [0,1,2] (by decide)];refine congrArg List.sum (mcl fun t _ => ?_);rw[sum_biUnion (fun r1 _ r2 _ hne=>dl.mpr fun row h1 h2=>
    hne ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1)),
    hbr (List.range (#A / 2+1)) List.nodup_range]
   refine congrArg List.sum (mcl fun r _ => ?_)
   rw[sum_congr rfl (fun row hrow=>by rw[(mf.mp hrow).2.1,(mf.mp hrow).2.2]),
    sct,smul_eq_mul]
   by_cases hdx:1≤ r∧2*r+2 - t≤#A
   · rw[if_pos hdx,mul_assoc]
   · rw[if_neg hdx]
     have hbj:((fE A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=t)=∅:=
      eq_empty_iff_forall_notMem.mpr fun row hrow=>by
       have ⟨hf,hrc,htc⟩:=mf.mp hrow;have br:=(v7 hA hinj hbA haA hba).1 row hf
       exact hdx ⟨by have:=br.2.2.2.2.2.1;omega,by have:=br.2.2.2.2.2.2.2;omega⟩
     rw[hbj,card_empty,zero_mul]
  rw[sum_congr rfl hbp];have hbs:∀ (L:List ℕ) (f:ZMod M×ZMod M→ℕ→ℕ),
   A.offDiag.sum (fun p=>(L.map (f p)).sum)=(L.map fun t=>A.offDiag.sum (fun p=>f p t)).sum:=fun L f=>by
   induction L with
   | nil=>simp
   | cons a tl ih=>simp only[qmc,qsc,sad,ih]
  rw[hbs];refine congrArg List.sum (mcl fun t _ => ?_);rw[hbs];refine congrArg List.sum (mcl fun r _ => ?_);split_ifs <;> [simp[vb,sum_mul];simp]
 rw[w,hbo];refine card_bij (fun ⟨z,⟨b,a⟩⟩ hp=>
  let Vb:=if h:∃ V∈A.powersetCard (s - 2),2*b+ ∑ x∈V,x=z then Classical.choose h else ∅
  let Va:=if h:∃ V∈A.powersetCard (s - 2),2*a+ ∑ x∈V,x=z then Classical.choose h else ∅
  ⟨(b,a),⟨(Vb\Va,Va\Vb),Vb∩Va⟩⟩)
  (fun ⟨z,⟨b,a⟩⟩ hp=>by
   have ⟨hzK,hpf⟩:=msg.mp hp;have ⟨hodd,hok⟩:=mf.mp hpf;have ⟨hbA,haA,hba⟩:=mo.mp hodd
   have hbt:∀ u∈A,(isP u z∨isT u z)→∃ V∈A.powersetCard (s - 2),2*u+ ∑ x∈V,x=z∧(u∈V↔isT u z):=fun u _ hor=>by
    rcases hor with hp' | ht'
    · have ⟨_,V,hV,hz⟩:=vo.mp hp'
      refine ⟨V,qmp.mpr ⟨(qmp.mp hV).1.trans (es _ _),(qmp.mp hV).2⟩,hz,
       ⟨fun h=>absurd h (fun h=>(me.mp ((qmp.mp hV).1 h)).1 rfl),
        fun ht'' =>absurd ht'' (dl.mp (o z) hp')⟩⟩
    · have ⟨_,V,hV,huV,hz⟩:=vh.mp ht';exact ⟨V,hV,hz,⟨fun _ => ht',fun _ => huV⟩⟩
   have hbu:isP b z∨isT b z:=by dsimp[okPair] at hok;split_ifs at hok <;> tauto
   have hbw:isP a z∨isT a z:=by dsimp[okPair] at hok;split_ifs at hok <;> tauto
   have hbx:∃ V∈A.powersetCard (s - 2),2*b+ ∑ x∈V,x=z:=let ⟨V,h1,h2,_⟩:=hbt b hbA hbu;⟨V,h1,h2⟩
   have hby:∃ V∈A.powersetCard (s - 2),2*a+ ∑ x∈V,x=z:=let ⟨V,h1,h2,_⟩:=hbt a haA hbw;⟨V,h1,h2⟩
   set Vb:=Classical.choose hbx;set Va:=Classical.choose hby
   have hVb:=ccs hbx;have hVa:=ccs hby
   have hcb:=(qmp.mp hVb.1).1;have hcc:=(qmp.mp hVb.1).2;have hcd:=(qmp.mp hVa.1).1;have hce:=(qmp.mp hVa.1).2
   have hcf:b∈Vb↔isT b z:=by
    rcases hbt b hbA hbu with ⟨V',hV',hz',hiff⟩
    have v:Vb=V':=vj hA hcb (qmp.mp hV').1 (hcc.trans (qmp.mp hV').2.symm) (by linear_combination hVb.2 - hz')
    rw[v];exact hiff
   have hcg:a∈Va↔isT a z:=by
    rcases hbt a haA hbw with ⟨V',hV',hz',hiff⟩
    have v:Va=V':=vj hA hcd (qmp.mp hV').1 (hce.trans (qmp.mp hV').2.symm) (by linear_combination hVa.2 - hz')
    rw[v];exact hiff
   have hch:#(Vb\Va)=#(Va\Vb):=by
    have h1:=card_sdiff_add_card_inter Vb Va;have h2:=card_sdiff_add_card_inter Va Vb;rw[inter_comm] at h2;rw[hcc] at h1;rw[hce] at h2;omega
   have hci:2*b+ ∑ x∈Vb\Va,x=2*a+ ∑ x∈Va\Vb,x:=by
    have h1:=sum_sdiff (inter_subset_left (s₁:=Vb) (s₂:=Va)) (f:=id);have h2:=sum_sdiff (inter_subset_right (s₁:=Vb) (s₂:=Va)) (f:=id);rw[sdiff_inter_self_left] at h1;rw[sdiff_inter_self_right] at h2;dsimp[id] at h1 h2;linear_combination hVb.2 - hVa.2+h1 - h2
   have hcj:(Vb\Va).Nonempty:=by
    by_contra he;rw[nne2] at he
    have hQ0:Va\Vb=∅:=cez.mp (by rw[← hch,he,card_empty])
    rw[he,hQ0,sum_empty,add_zero,add_zero] at hci;exact hba (hinj hbA haA hci)
   have hfe:(Vb\Va,Va\Vb)∈fE A b a:=mf.mpr
    ⟨mem_product.mpr ⟨mpw.mpr (sds.trans hcb),mpw.mpr (sds.trans hcd)⟩,
     disjoint_sdiff_sdiff,hcj,hch,hci⟩
   have hcm:Vb∩Va∈validC (b,a) (Vb\Va,Va\Vb):=by
    have hcn:#(Vb\Va)≤ s - 2:=by have h1:=card_sdiff_add_card_inter Vb Va;rw[hcc] at h1;omega
    dsimp only[validC];rw[if_pos hcn];have hco:Vb∩Va⊆A\(Vb\Va∪Va\Vb):=fun x hx=>
     have ⟨h1,h2⟩:=mem_inter.mp hx
     msd.mpr ⟨hcb h1,fun hu=>(mu.mp hu).elim (fun h=>(msd.mp h).2 h2) (fun h=>(msd.mp h).2 h1)⟩
    have hCc:#(Vb∩Va)=s - 2 - #(Vb\Va):=by
     have h1:=card_sdiff_add_card_inter Vb Va;rw[hcc] at h1;omega
    refine mf.mpr ⟨qmp.mpr ⟨hco,hCc⟩,?_⟩
    have hbm:(b∈Vb∩Va∨b∈Vb\Va)↔b∈Vb:=by
     simp only[mem_inter,msd];constructor;rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h;intro h;by_cases h':b∈Va;left;exact ⟨h,h' ⟩;right;exact ⟨h,h' ⟩
    have ham:(a∈Vb∩Va∨a∈Va\Vb)↔a∈Va:=by
     simp only[mem_inter,msd];constructor;rintro (⟨_,h⟩ | ⟨h,_⟩) <;> exact h;intro h;by_cases h':a∈Vb;left;exact ⟨h',h⟩;right;exact ⟨h,h' ⟩
    simp only[hbm,ham,hcf,hcg];dsimp[okPair] at hok
    have hj:i=0∨i=1∨i=2:=by omega
    rcases hj with rfl | rfl | rfl
    · simp only[itt] at hok;have hp1:=hok.1;have hp2:=hok.2;have h1f:¬ isT b z:=dl.mp (o z) hp1;have h2f:¬ isT a z:=dl.mp (o z) hp2;simp[h1f,h2f]
    · simp only[show ¬(1=0) by decide,itf,itt] at hok
      rcases hok with ⟨hp1,ht2⟩ | ⟨ht1,hp2⟩
      · rw[if_neg (dl.mp (o z) hp1),if_pos ht2]
      · rw[if_pos ht1,if_neg (dl.mp (o z) hp2)]
    · simp only[show ¬(2=0) by decide,show ¬(2=1) by decide,itf] at hok;simp[hok.1,hok.2]
   simp only[dif_pos hbx,dif_pos hby];exact msg.mpr ⟨hodd,msg.mpr ⟨hfe,hcm⟩⟩)
  (fun ⟨z1,⟨b1,a1⟩⟩ h1 ⟨z2,⟨b2,a2⟩⟩ h2 heq=>by
   have hcw:(b1,a1)=(b2,a2):=(Sigma.mk.inj heq).1;have ⟨hb_eq,ha_eq⟩:=Prod.mk.inj hcw;subst hb_eq ha_eq;have hcx:=eq_of_heq (Sigma.mk.inj heq).2;have hcy:_ = _:=(Sigma.mk.inj hcx).1;have hcz:_ = _:=eq_of_heq (Sigma.mk.inj hcx).2;have hda:(if h:∃ V∈A.powersetCard (s - 2),2*b1+ ∑ x∈V,x=z1 then Classical.choose h else ∅)=
    (if h:∃ V∈A.powersetCard (s - 2),2*b1+ ∑ x∈V,x=z2 then Classical.choose h else ∅):=by
    set V1b:=if h:∃ V∈A.powersetCard (s - 2),2*b1+ ∑ x∈V,x=z1 then Classical.choose h else ∅
    set V1a:=if h:∃ V∈A.powersetCard (s - 2),2*a1+ ∑ x∈V,x=z1 then Classical.choose h else ∅
    set V2b:=if h:∃ V∈A.powersetCard (s - 2),2*b1+ ∑ x∈V,x=z2 then Classical.choose h else ∅
    set V2a:=if h:∃ V∈A.powersetCard (s - 2),2*a1+ ∑ x∈V,x=z2 then Classical.choose h else ∅
    have hP:V1b\V1a=V2b\V2a:=congrArg Prod.fst hcy;have hC:V1b∩V1a=V2b∩V2a:=hcz;rw[← sdiff_union_inter V1b V1a,← sdiff_union_inter V2b V2a,hP,hC]
   have hdb:=(mf.mp (msg.mp h1).2).2;have hdc:=(mf.mp (msg.mp h2).2).2
   have hdd:∃ V∈A.powersetCard (s - 2),2*b1+ ∑ x∈V,x=z1:=by
    have:isP b1 z1∨isT b1 z1:=by dsimp[okPair] at hdb;split_ifs at hdb <;> tauto
    rcases this with hp' | ht'
    · rcases vo.mp hp' with ⟨_,V,hV,hz⟩;exact ⟨V,qmp.mpr ⟨(qmp.mp hV).1.trans (es _ _),(qmp.mp hV).2⟩,hz⟩
    · rcases vh.mp ht' with ⟨_,V,hV,_,hz⟩;exact ⟨V,hV,hz⟩
   have hde:∃ V∈A.powersetCard (s - 2),2*b1+ ∑ x∈V,x=z2:=by
    have:isP b1 z2∨isT b1 z2:=by dsimp[okPair] at hdc;split_ifs at hdc <;> tauto
    rcases this with hp' | ht'
    · rcases vo.mp hp' with ⟨_,V,hV,hz⟩;exact ⟨V,qmp.mpr ⟨(qmp.mp hV).1.trans (es _ _),(qmp.mp hV).2⟩,hz⟩
    · rcases vh.mp ht' with ⟨_,V,hV,_,hz⟩;exact ⟨V,hV,hz⟩
   simp only[dif_pos hdd,dif_pos hde] at hda
   have hdf:z1=z2:=by rw[← (ccs hdd).2,← (ccs hde).2,hda]
   subst hdf;rfl)
  (fun ⟨⟨b,a⟩,⟨⟨P,Q⟩,C⟩⟩ hs=>by
   have ⟨hodd,hs2' ⟩:=msg.mp hs;have ⟨hfe,hC⟩:=msg.mp hs2';have ⟨hbA,haA,hba⟩:=mo.mp hodd;have br:=(v7 hA hinj hbA haA hba).1 (P,Q) hfe;dsimp only[validC] at hC;by_cases hcn:#P≤ s - 2
   swap;· rw[if_neg hcn] at hC;exact absurd hC (notMem_empty _)
   rw[if_pos hcn] at hC;have ⟨hCp,hmi⟩:=mf.mp hC;have ⟨hCsub,hCc⟩:=qmp.mp hCp;have hPC:Disjoint P C:=disjoint_right.mpr fun x hx=>fun hP=>(msd.mp (hCsub hx)).2 (mem_union_left _ hP);have hQC:Disjoint Q C:=disjoint_right.mpr fun x hx=>fun hQ=>(msd.mp (hCsub hx)).2 (mem_union_right _ hQ)
   let Vb:=P∪C;let Va:=Q∪C
   have hcb:Vb⊆A:=union_subset br.1 (hCsub.trans sds);have hcd:Va⊆A:=union_subset br.2.1 (hCsub.trans sds)
   have hcc:#Vb=s - 2:=by change #(P∪C)=s - 2;rw[cud hPC,hCc];omega
   have hce:#Va=s - 2:=by
    have hPQ:#P=#Q:=br.2.2.2.2.1;change #(Q∪C)=s - 2;rw[cud hQC,hCc,← hPQ];omega
   let z:=2*b+ ∑ x∈Vb,x
   have hdk:2*a+ ∑ x∈Va,x=z:=by
    dsimp[z,Vb,Va];rw[sum_union hPC,sum_union hQC];linear_combination -br.2.2.2.1
   have hdl:Vb∈A.powersetCard (s - 2):=qmp.mpr ⟨hcb,hcc⟩;have hdm:Va∈A.powersetCard (s - 2):=qmp.mpr ⟨hcd,hce⟩;have ⟨hw,h2b,hws⟩:=vk hbA hcb
   rw[hcc,show s - 2+2=s by omega] at hw;have hzK:z∈lK A s:=mf.mpr ⟨mem_univ _,va b Vb,hw,⟨b,hbA,h2b⟩,hws⟩
   have hdo:(isP b z↔b∉Vb)∧(isT b z↔b∈Vb):=by
    constructor
    · constructor
      · intro hp' hbV;exact absurd (vh.mpr ⟨hbA,Vb,hdl,hbV,rfl⟩) (dl.mp (o z) hp')
      · intro hbn;exact vo.mpr ⟨hbA,Vb,qmp.mpr ⟨fun x hx=>me.mpr ⟨fun h=>hbn (h ▸ hx),hcb hx⟩,hcc⟩,rfl⟩
    · constructor
      · intro ht';have ⟨_,V',hV',hbV',hz' ⟩:=vh.mp ht'
        rwa [vj hA hcb (qmp.mp hV').1 (hcc.trans (qmp.mp hV').2.symm) (by linear_combination -hz')]
      · intro hbV;exact vh.mpr ⟨hbA,Vb,hdl,hbV,rfl⟩
   have hdp:(isP a z↔a∉Va)∧(isT a z↔a∈Va):=by
    constructor
    · constructor
      · intro hp' haV;exact absurd (vh.mpr ⟨haA,Va,hdm,haV,hdk⟩) (dl.mp (o z) hp')
      · intro han;exact vo.mpr ⟨haA,Va,qmp.mpr ⟨fun x hx=>me.mpr ⟨fun h=>han (h ▸ hx),hcd hx⟩,hce⟩,hdk⟩
    · constructor
      · intro ht';have ⟨_,V',hV',haV',hz' ⟩:=vh.mp ht'
        rwa [vj hA hcd (qmp.mp hV').1 (hce.trans (qmp.mp hV').2.symm) (by linear_combination hdk - hz')]
      · intro haV;exact vh.mpr ⟨haA,Va,hdm,haV,hdk⟩
   have hok:okPair z (b,a):=by
    dsimp[okPair]
    have h1:(if b∈C∨b∈P then (1:ℕ) else 0)=if b∈Vb then 1 else 0:=by congr 1;exact propext (by simp[Vb,or_comm])
    have h2:(if a∈C∨a∈Q then (1:ℕ) else 0)=if a∈Va then 1 else 0:=by congr 1;exact propext (by simp[Va,or_comm])
    rw[h1,h2] at hmi;by_cases hbv:b∈Vb <;> by_cases hav:a∈Va <;> simp[hbv,hav] at hmi ⊢
    · subst hmi;exact ⟨hdo.2.mpr hbv,hdp.2.mpr hav⟩
    · subst hmi;exact oR ⟨hdo.2.mpr hbv,hdp.1.mpr hav⟩
    · subst hmi;exact oL ⟨hdo.1.mpr hbv,hdp.2.mpr hav⟩
    · subst hmi;exact ⟨hdo.1.mpr hbv,hdp.1.mpr hav⟩
   have hbx:∃ V∈A.powersetCard (s - 2),2*b+ ∑ x∈V,x=z:=⟨Vb,hdl,rfl⟩;have hby:∃ V∈A.powersetCard (s - 2),2*a+ ∑ x∈V,x=z:=⟨Va,hdm,hdk⟩;have hdr:Classical.choose hbx=Vb:=vj hA (qmp.mp (ccs hbx).1).1 hcb
    ((qmp.mp (ccs hbx).1).2.trans hcc.symm) (by linear_combination (ccs hbx).2)
   have hds:Classical.choose hby=Va:=vj hA (qmp.mp (ccs hby).1).1 hcd
    ((qmp.mp (ccs hby).1).2.trans hce.symm) (by linear_combination (ccs hby).2 - hdk)
   refine ⟨⟨z,(b,a)⟩,msg.mpr ⟨hzK,mf.mpr ⟨hodd,hok⟩⟩,?_⟩;simp only[dif_pos hbx,dif_pos hby,hdr,hds]
   have hdt:Vb\Va=P:=by ext x;simp only[Vb,Va,msd,mu];constructor;rintro ⟨h | h,hn⟩;exact h;exact absurd (oR h) hn;intro h;exact ⟨oL h,fun ho=>ho.elim (dl.mp br.2.2.1 h) (dl.mp hPC h)⟩
   have hdu:Va\Vb=Q:=by ext x;simp only[Vb,Va,msd,mu];constructor;rintro ⟨h | h,hn⟩;exact h;exact absurd (oR h) hn;intro h;exact ⟨oL h,fun ho=>ho.elim (disjoint_right.mp br.2.2.1 h) (dl.mp hQC h)⟩
   have hcz:Vb∩Va=C:=by ext x;simp only[Vb,Va,mem_inter,mu];constructor;rintro ⟨h1 | h1,h2 | h2⟩;exact absurd h2 (dl.mp br.2.2.1 h1);exact h2;exact h1;exact h1;intro h;exact ⟨oR h,oR h⟩
   rw[hdt,hdu,hcz])
lemma w9 (n s:ℕ):(zL n s).Nodup:=by
 unfold zL;dsimp only;split_ifs with h
 · simp
 · rw[List.nodup_flatMap]
   refine ⟨fun x _ => List.Nodup.map (fun _ _ he=>by have:=congrArg Prod.snd he;omega) List.nodup_range,
    List.nodup_range.pairwise_of_forall_ne (fun x1 _ x2 _ hne=>fun p h1 h2=>by
     rcases List.mem_map.mp h1 with ⟨_,_,rfl⟩;rcases List.mem_map.mp h2 with ⟨_,_,he⟩;exact hne (congrArg Prod.fst he).symm)⟩
lemma wF {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {s:ℕ} (hs2:2≤ s) (hsn:s≤#A)
 {x:ℕ} (hx:x∈xV #A s) :
 vl A s x≤
  ((zL #A s).map fun p=>
   if p.1=x then (#A - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0))*zCount A s p.1 p.2
   else 0).sum:=by
 have hx1:1≤ x:=by
  unfold xV at hx;dsimp only at hx;split_ifs at hx with h
  · simp at hx;omega
  · rcases List.mem_map.mp hx with ⟨_,_,rfl⟩;omega
 have b:∀ z∈(lK A s).filter (fun z=>#(pL A s z)=x),
  #(A.filter fun a=>¬ v8 A a s z)≤
   #A - (s - 2) - x - (if 2≤ x+#(tL A s z) then 1 else 0):=fun z hz=>by
  have c:=(mf.mp hz).2
  have d:=w4 hA hinj hs2 (by omega:1≤#(pL A s z))
  rw[c] at d;have hpart:=card_filter_add_card_filter_not (s:=A) (p:=fun a=>v8 A a s z);omega
 calc vl A s x
     ≤((lK A s).filter fun z=>#(pL A s z)=x).sum fun z=>
         #A - (s - 2) - x - (if 2≤ x+#(tL A s z) then 1 else 0):=sum_le_sum b
   _ = ((zL #A s).map fun p=>
         if p.1=x then (#A - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0))*zCount A s p.1 p.2
         else 0).sum:=by
       rw[← List.sum_toFinset _ (w9 #A s)];have e:((zL #A s).toFinset:Set (ℕ×ℕ)).PairwiseDisjoint
           (fun p=>(lK A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2):=
         fun p1 _ p2 _ hne=>dl.mpr fun z h1 h2=>
           hne (Prod.ext ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1)
             ((mf.mp h1).2.2.symm.trans (mf.mp h2).2.2))
       have f:((lK A s).filter fun z=>#(pL A s z)=x)=
           ((zL #A s).toFinset.filter fun p=>p.1=x).biUnion
             fun p=>(lK A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2:=by
         ext z;simp only[mf,mem_biUnion,List.mem_toFinset];constructor
         · rintro ⟨hzK,c⟩;refine ⟨(x,#(tL A s z)),⟨?_,rfl⟩,hzK,c,rfl⟩
           have g:=vM hA hinj hs2 hsn (by omega:0<#(pL A s z)+#(tL A s z))
           rwa [c] at g
         · rintro ⟨p,⟨_,k⟩,hzK,h1,_⟩;exact ⟨hzK,h1.trans k⟩
       rw[f,sum_biUnion (fun p1 h1 p2 h2 hne=>e (mf.mp h1).1 (mf.mp h2).1 hne),
           sum_filter]
       refine sum_congr rfl fun p _ => ?_;by_cases k:p.1=x
       · rw[if_pos k]
         have j: ∑ z∈(lK A s).filter (fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2),
             (#A - (s - 2) - x - if 2≤ x+#(tL A s z) then 1 else 0)=
           ∑ _z∈(lK A s).filter (fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2),
             (#A - (s - 2) - x - if 2≤ x+p.2 then 1 else 0):=
           sum_congr rfl fun z hz=>by rw[(mf.mp hz).2.2]
         rw[j,sct,smul_eq_mul,mul_comm];dsimp only[zCount];rw[k,if_pos rfl]
       · rw[if_neg k];simp[k]
lemma ww {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {s:ℕ} (hs2:2≤ s) (hsn:s≤#A) :
 ((xV #A s).map fun x=>vl A s x).sum+#A*Nat.choose (#A - 1) (s - 2)+#A*#(lK A (s - 1))≤
 #A*#(lK A s):=by
 have hL3:=wt hA hs2 hsn
 have b:(xV #A s).Nodup:=by
  unfold xV;dsimp only;split_ifs with h
  · simp
  · exact List.Nodup.map (fun _ _ he=>by omega) List.nodup_range
 have hle:((xV #A s).map fun x=>vl A s x).sum≤(lK A s).sum fun z=>#(A.filter fun a=>¬ v8 A a s z):=by
  rw[← List.sum_toFinset _ b];have c:((xV #A s).toFinset:Set ℕ).PairwiseDisjoint
   (fun x=>(lK A s).filter fun z=>#(pL A s z)=x):=
   fun x1 _ x2 _ hne=>dl.mpr fun z h1 h2=>
    hne ((mf.mp h1).2.symm.trans (mf.mp h2).2)
  dsimp[vl];rw[← sum_biUnion c];exact Finset.sum_le_sum_of_subset (biUnion_subset.mpr fun _ _ => fsu _ _)
 omega
lemma wg {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {s:ℕ} (hs2:2≤ s) (hsn:s≤#A) :
 v9 A (s - 1)=((xV #A s).map fun x=>x*vl A s x).sum:=by
 have c:(xV #A s).Nodup:=by
  unfold xV;dsimp only;split_ifs with h
  · simp
  · exact List.Nodup.map (fun _ _ he=>by omega) List.nodup_range
 have d:((xV #A s).map fun x=>x*vl A s x).sum=
  (lK A s).sum fun z=>#(pL A s z)*#(A.filter fun a=>¬ v8 A a s z):=by
  rw[← List.sum_toFinset _ c];have e:((xV #A s).toFinset:Set ℕ).PairwiseDisjoint
   (fun x=>(lK A s).filter fun z=>#(pL A s z)=x):=
   fun x1 _ x2 _ hne=>dl.mpr fun z h1 h2=>
    hne ((mf.mp h1).2.symm.trans (mf.mp h2).2)
  calc _ = ((xV #A s).toFinset).sum fun x=>((lK A s).filter fun z=>#(pL A s z)=x).sum
            fun z=>#(pL A s z)*#(A.filter fun a=>¬ v8 A a s z):=
          sum_congr rfl fun x _ => by
            dsimp[vl];rw[mul_sum]
            exact sum_congr rfl fun z hz=>by rw[(mf.mp hz).2]
    _ = (((xV #A s).toFinset).biUnion fun x=>(lK A s).filter fun z=>#(pL A s z)=x).sum
          fun z=>#(pL A s z)*#(A.filter fun a=>¬ v8 A a s z):=(sum_biUnion e).symm
    _ = _:=sum_subset (biUnion_subset.mpr fun _ _ => fsu _ _) fun z hz hnot=>by
          by_cases hx0:#(pL A s z)=0
          · rw[hx0,zero_mul]
          · exfalso;apply hnot
            have f:=vM hA hinj hs2 hsn (by omega:0<#(pL A s z)+#(tL A s z))
            have g:#(pL A s z)∈xV #A s:=by
              unfold zL at f;unfold xV;dsimp only at f ⊢;split_ifs at f ⊢ with h
              · simp at f ⊢;exact f.1
              · rcases List.mem_flatMap.mp f with ⟨x',hx'r,hx'm⟩
                rcases List.mem_map.mp hx'm with ⟨_,_,he⟩;have hxeq:x' =#(pL A s z):=congrArg Prod.fst he;have hlt:=List.mem_range.mp hx'r
                exact List.mem_map.mpr ⟨#(pL A s z) - 1,List.mem_range.mpr (by omega),by omega⟩
            exact mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr g,mf.mpr ⟨hz,rfl⟩⟩
 rw[d]
 let Lset:=A.offDiag.sigma fun p=>
  (((A.erase p.1).erase p.2).powersetCard (s - 1 - 1)).filter fun V=>
   ¬ v8 A p.2 (s - 1+1) (2*p.1+ ∑ x∈V,x)
 let Rset:=(lK A s).sigma fun z=>pL A s z×ˢ (A.filter fun a=>¬ v8 A a s z)
 have j:v9 A (s - 1)=#Lset:=(card_sigma _ _).symm
 have k:(lK A s).sum (fun z=>#(pL A s z)*#(A.filter fun a=>¬ v8 A a s z))=#Rset:=by
  rw[card_sigma];exact sum_congr rfl fun _ _ => (card_product _ _).symm
 rw[j,k];refine card_bij (fun ⟨p,V⟩ _ => ⟨2*p.1+ ∑ x∈V,x,(p.1,p.2)⟩)
  (fun ⟨⟨b,a⟩,V⟩ h=>by
   have ⟨hodd,hf⟩:=msg.mp h;have ⟨hbA,haA,_⟩:=mo.mp hodd;have ⟨hVp,hnu⟩:=mf.mp hf;have ⟨y,hVc⟩:=qmp.mp hVp
   have l:#V=s - 2:=by omega
   have m:V∈(A.erase b).powersetCard (s - 2):=qmp.mpr
    ⟨fun x hx=>me.mpr ⟨(me.mp (qme (y hx))).1,
     qme (qme (y hx))⟩,l ⟩
   have ⟨hw,h2b,hws⟩:=vk hbA (y.trans ((es _ _).trans (es _ _)))
   rw[l,show s - 2+2=s by omega] at hw
   have n:¬ v8 A a s (2*b+ ∑ x∈V,x):=by rwa [show s - 1+1=s by omega] at hnu
   exact msg.mpr ⟨mf.mpr ⟨mem_univ _,va b V,hw,⟨b,hbA,h2b⟩,hws⟩,
    mem_product.mpr ⟨vo.mpr ⟨hbA,V,m,rfl⟩,mf.mpr ⟨haA,n ⟩⟩⟩)
  (fun ⟨⟨b1,a1⟩,V1⟩ h1 ⟨⟨b2,a2⟩,V2⟩ h2 heq=>by
   have o:2*b1+ ∑ x∈V1,x=2*b2+ ∑ x∈V2,x:=(Sigma.mk.inj heq).1;have q:(b1,a1)=(b2,a2):=eq_of_heq (Sigma.mk.inj heq).2;have ⟨hb_eq,ha_eq⟩:=Prod.mk.inj q;subst hb_eq ha_eq;have r:=qmp.mp (mf.mp (msg.mp h1).2).1;have t:=qmp.mp (mf.mp (msg.mp h2).2).1;have u:=vj hA (r.1.trans ((es _ _).trans (es _ _)))
    (t.1.trans ((es _ _).trans (es _ _)))
    (r.2.trans t.2.symm) (by linear_combination o)
   subst u;rfl)
  (fun ⟨z,⟨b,a⟩⟩ h=>by
   have ⟨_,hp⟩:=msg.mp h;have ⟨hbP,haU⟩:=mem_product.mp hp;rcases vo.mp hbP with ⟨hbA,V,m,hz⟩;have ⟨haA,hnu⟩:=mf.mp haU;have ⟨hw,h2b,hws⟩:=vk hbA ((qmp.mp m).1.trans (es _ _))
   rw[(qmp.mp m).2,show s - 2+2=s by omega] at hw
   have v:b≠ a:=fun he=>hnu ⟨va b V,hw,by subst he;unfold va;simp;split_ifs <;> omega,hws.trans hz⟩
   have w:a∉V:=fun haV=>hnu ⟨va b V,hw,by unfold va;simp[haV],hws.trans hz⟩
   have y:V⊆(A.erase b).erase a:=fun x hx=>
    me.mpr ⟨fun he=>w (he ▸ hx),(qmp.mp m).1 hx⟩
   refine ⟨⟨(b,a),V⟩,msg.mpr ⟨mo.mpr ⟨hbA,haA,v⟩,
    mf.mpr ⟨qmp.mpr ⟨y,by rw[(qmp.mp m).2];omega⟩,
     by rwa [show s - 1+1=s by omega,hz]⟩⟩,by simp[hz]⟩)
lemma w7 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A)
 {V W:Finset (ZMod M)} (hVE:V⊆(A.erase b).erase a) (hWA:W⊆A.erase a)
 (hWc:#W=#V) (hWs:2*b+ ∑ x∈V,x=2*a+ ∑ x∈W,x):b∉W:=fun hbW=>by
 have c:b∉V:=fun h=>(me.mp (qme (hVE h))).1 rfl
 let m:ZMod M→ℕ:=fun z=>(if z∈W.erase b then 1 else 0)+(if z=a then 2 else 0)
 have d: ∑ z∈A,m z=#(insert b V):=by
  rw[sad,show ∑ z∈A,(if z∈W.erase b then 1 else 0)=#(W.erase b) by
   rw[sbl,Nat.cast_id];congr 1;ext z;simp only[mf,ari];exact fun h=>qme (hWA (qme h)),
   show ∑ z∈A,(if z=a then 2 else 0)=2 by simp[haA],
   cem hbW,cin c]
  have:=cp.mpr ⟨b,hbW⟩;omega
 have e: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈insert b V,z:=by
  have f: ∑ z∈A,(m z:ZMod M)*z=(∑ z∈A,if z∈W.erase b then z else 0)+ ∑ z∈A,if z=a then 2*z else 0:=by
   rw[← sad];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
  have g: ∑ z∈A,(if z∈W.erase b then z else 0)= ∑ z∈W.erase b,z:=by
   rw[← sum_filter];congr 1;ext z;simp only[mf,ari];exact fun h=>qme (hWA (qme h))
  have j:=as2 W id hbW;dsimp[id] at j
  rw[f,g,show ∑ z∈A,(if z=a then 2*z else 0)=2*a by simp[haA],sum_insert c]
  linear_combination j - hWs
 have k:=z1 hA (is2 hbA (hVE.trans ((es _ _).trans (es _ _)))) m d e a haA;dsimp[m] at k;simp only[itt] at k;split_ifs at k <;> omega
set_option maxHeartbeats 1600000 in
lemma wb {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {k:ℕ} (hk1:1≤ k) (hkn:k≤#A - 1) :
 let edges:=A.offDiag.sigma fun p=>
  (((A.erase p.1).erase p.2).powersetCard (k - 1)).filter fun V=>z0 A (insert p.1 V) p.1 p.2=true;
 #edges=((List.range (#A / 2+1)).map fun r=>
  if 1≤ r∧2*r+2≤#A then vb A 0 r*iComb ((#A:Int) - 2 - 2*(r:Int)) ((k:Int) - 1 - (r:Int))
  else 0).sum∧
 edges.sum (fun ⟨p,V⟩=>
  if h:∃ W⊆(A.erase p.1).erase p.2,#W=#V∧2*p.1+ ∑ x∈V,x=2*p.2+ ∑ x∈W,x
  then #(V\Classical.choose h) else 0)=
 ((List.range (#A / 2+1)).map fun r=>
  if 1≤ r∧2*r+2≤#A then r*vb A 0 r*iComb ((#A:Int) - 2 - 2*(r:Int)) ((k:Int) - 1 - (r:Int))
  else 0).sum:=by
 intro edges
 let rhsSet:=A.offDiag.sigma fun p=>
  ((fE A p.1 p.2).filter fun row=>eT p.1 p.2 row=0∧#row.1≤ k - 1).sigma fun row=>
   (((A.erase p.1).erase p.2)\(row.1∪row.2)).powersetCard (k - 1 - #row.1)
 have b:∀ (w:(r:ℕ)→ℕ),
  edges.sum (fun ⟨p,V⟩=>
   if h:∃ W⊆(A.erase p.1).erase p.2,#W=#V∧2*p.1+ ∑ x∈V,x=2*p.2+ ∑ x∈W,x
   then w #(V\Classical.choose h) else 0)=
  ((List.range (#A / 2+1)).map fun r=>
   if 1≤ r∧2*r+2≤#A then w r*vb A 0 r*iComb ((#A:Int) - 2 - 2*(r:Int)) ((k:Int) - 1 - (r:Int))
   else 0).sum:=fun w=>by
  have c:edges.sum (fun ⟨p,V⟩=>
   if h:∃ W⊆(A.erase p.1).erase p.2,#W=#V∧2*p.1+ ∑ x∈V,x=2*p.2+ ∑ x∈W,x
   then w #(V\Classical.choose h) else 0)=
   rhsSet.sum (fun ⟨_,⟨row,_⟩⟩=>w #row.1):=by
   refine sum_bij (fun ⟨p,V⟩ he=>
    let hW:∃ W⊆(A.erase p.1).erase p.2,#W=#V∧2*p.1+ ∑ x∈V,x=2*p.2+ ∑ x∈W,x:=by
     have ⟨hodd,hf⟩:=msg.mp he;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have ⟨hVp,haa⟩:=mf.mp hf;have d:=(qmp.mp hVp).1;have e:p.1∉V:=fun h=>(me.mp (qme (d h))).1 rfl;rcases of_decide_eq_true haa with ⟨W,hWA,hy,hz⟩;rw[erase_insert e] at hy hz
     have g:p.1∉W:=fun hbW=>by
      let m:ZMod M→ℕ:=fun z=>(if z∈W.erase p.1 then 1 else 0)+(if z=p.2 then 2 else 0)
      have j: ∑ z∈A,m z=#(insert p.1 V):=by
       rw[sad,show ∑ z∈A,(if z∈W.erase p.1 then 1 else 0)=#(W.erase p.1) by
        rw[sbl,Nat.cast_id];congr 1;ext z;simp only[mf,ari];exact fun h=>qme (hWA (qme h)),
        show ∑ z∈A,(if z=p.2 then 2 else 0)=2 by simp[haA],
        cem hbW,cin e]
       have:=cp.mpr ⟨p.1,hbW⟩;omega
      have l: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈insert p.1 V,z:=by
       have n: ∑ z∈A,(m z:ZMod M)*z=(∑ z∈A,if z∈W.erase p.1 then z else 0)+ ∑ z∈A,if z=p.2 then 2*z else 0:=by
        rw[← sad];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
       have o: ∑ z∈A,(if z∈W.erase p.1 then z else 0)= ∑ z∈W.erase p.1,z:=by
        rw[← sum_filter];congr 1;ext z;simp only[mf,ari];exact fun h=>qme (hWA (qme h))
       have q:=as2 W id hbW;dsimp[id] at q
       rw[n,o,show ∑ z∈A,(if z=p.2 then 2*z else 0)=2*p.2 by simp[haA],sum_insert e]
       linear_combination q - hz
      have s:=z1 hA (is2 hbA (d.trans ((es _ _).trans (es _ _)))) m j l p.2 haA;dsimp[m] at s;simp only[itt] at s;split_ifs at s <;> omega
     exact ⟨W,fun x hx=>me.mpr ⟨(me.mp (hWA hx)).1,me.mpr ⟨fun h=>g (h ▸ hx),qme (hWA hx)⟩⟩,hy,hz⟩
    let W:=Classical.choose hW
    ⟨p,⟨(V\W,W\V),V∩W⟩⟩)
    (fun ⟨p,V⟩ he=>by
     have ⟨hodd,hf⟩:=msg.mp he;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have ⟨hVp,haa⟩:=mf.mp hf;have ⟨d,hw⟩:=qmp.mp hVp;have t:(A.erase p.1).erase p.2⊆A:=(es _ _).trans (es _ _)
     have u:∃ W⊆(A.erase p.1).erase p.2,#W=#V∧2*p.1+ ∑ x∈V,x=2*p.2+ ∑ x∈W,x:=by
      have e:p.1∉V:=fun h=>(me.mp (qme (d h))).1 rfl;rcases of_decide_eq_true haa with ⟨W,hWA,hy,hz⟩;rw[erase_insert e] at hy hz
      have g:p.1∉W:=fun hbW=>by
       let m:ZMod M→ℕ:=fun z=>(if z∈W.erase p.1 then 1 else 0)+(if z=p.2 then 2 else 0)
       have j: ∑ z∈A,m z=#(insert p.1 V):=by
        rw[sad,show ∑ z∈A,(if z∈W.erase p.1 then 1 else 0)=#(W.erase p.1) by
         rw[sbl,Nat.cast_id];congr 1;ext z;simp only[mf,ari];exact fun h=>qme (hWA (qme h)),
         show ∑ z∈A,(if z=p.2 then 2 else 0)=2 by simp[haA],
         cem hbW,cin e]
        have:=cp.mpr ⟨p.1,hbW⟩;omega
       have l: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈insert p.1 V,z:=by
        have n: ∑ z∈A,(m z:ZMod M)*z=(∑ z∈A,if z∈W.erase p.1 then z else 0)+ ∑ z∈A,if z=p.2 then 2*z else 0:=by
         rw[← sad];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
        have o: ∑ z∈A,(if z∈W.erase p.1 then z else 0)= ∑ z∈W.erase p.1,z:=by
         rw[← sum_filter];congr 1;ext z;simp only[mf,ari];exact fun h=>qme (hWA (qme h))
        have q:=as2 W id hbW;dsimp[id] at q
        rw[n,o,show ∑ z∈A,(if z=p.2 then 2*z else 0)=2*p.2 by simp[haA],sum_insert e]
        linear_combination q - hz
       have s:=z1 hA (is2 hbA (d.trans t)) m j l p.2 haA;dsimp[m] at s;simp only[itt] at s;split_ifs at s <;> omega
      exact ⟨W,fun x hx=>me.mpr ⟨(me.mp (hWA hx)).1,me.mpr ⟨fun h=>g (h ▸ hx),qme (hWA hx)⟩⟩,hy,hz⟩
     set W:=Classical.choose u
     have ⟨hv,hy,hz⟩:=ccs u
     have v:#(V\W)=#(W\V):=by
      have h1:=card_sdiff_add_card_inter V W;have h2:=card_sdiff_add_card_inter W V;rw[inter_comm] at h2;rw[hy] at h2;omega
     have y:2*p.1+ ∑ x∈V\W,x=2*p.2+ ∑ x∈W\V,x:=by
      have h1:=sum_sdiff (inter_subset_left (s₁:=V) (s₂:=W)) (f:=id);have h2:=sum_sdiff (inter_subset_right (s₁:=V) (s₂:=W)) (f:=id);rw[sdiff_inter_self_left] at h1;rw[sdiff_inter_self_right] at h2;dsimp[id] at h1 h2;linear_combination hz+h1 - h2
     have ha:(V\W).Nonempty:=by
      by_contra he';rw[nne2] at he'
      have hQ0:W\V=∅:=cez.mp (by rw[← v,he',card_empty])
      rw[he',hQ0,sum_empty,add_zero,add_zero] at y;exact hba (hinj hbA haA y)
     have hc:(V\W,W\V)∈fE A p.1 p.2:=mf.mpr
      ⟨mem_product.mpr ⟨mpw.mpr (sds.trans (d.trans t)),mpw.mpr (sds.trans (hv.trans t))⟩,
       disjoint_sdiff_sdiff,ha,v,y⟩
     have hd:eT p.1 p.2 (V\W,W\V)=0:=by
      unfold eT;have hg:p.1∉V\W:=fun h=>(me.mp (qme (d (msd.mp h).1))).1 rfl;have hh:p.2∉W\V:=fun h=>(me.mp (hv (msd.mp h).1)).1 rfl;simp[hg,hh]
     have hsd:#(V\W)+#(V∩W)=k - 1:=by rw[← hw];exact card_sdiff_add_card_inter V W
     have hi:V∩W∈(((A.erase p.1).erase p.2)\(V\W∪W\V)).powersetCard (k - 1 - #(V\W)):=
      qmp.mpr ⟨fun x hx=>msd.mpr ⟨d (mem_inter.mp hx).1,
       fun hu=>(mu.mp hu).elim (fun h=>(msd.mp h).2 (mem_inter.mp hx).2) (fun h=>(msd.mp h).2 (mem_inter.mp hx).1)⟩,
       by omega⟩
     exact msg.mpr ⟨hodd,msg.mpr ⟨mf.mpr ⟨hc,hd,by change #(V\W)≤ k - 1;omega⟩,hi⟩⟩)
    (fun ⟨p1,V1⟩ h1 ⟨p2,V2⟩ h2 heq=>by
     have hj:p1=p2:=(Sigma.mk.inj heq).1;subst hj;have hk:=eq_of_heq (Sigma.mk.inj heq).2;have hP:=congrArg Prod.fst (Sigma.mk.inj hk).1;have hC:=eq_of_heq (Sigma.mk.inj hk).2;dsimp only at hP hC
     have hl:V1=V2:=by
      rw[← sdiff_union_inter V1 _,← sdiff_union_inter V2 _,hP,hC]
     subst hl;rfl)
    (fun ⟨p,⟨⟨P,Q⟩,C⟩⟩ hs=>by
     have ⟨hodd,hs2' ⟩:=msg.mp hs;have ⟨hrow,hC⟩:=msg.mp hs2';have ⟨hc,hd,hle_k⟩:=mf.mp hrow;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have br:=(v7 hA hinj hbA haA hba).1 (P,Q) hc;have ⟨hb_nQ,ha_nP⟩:=vg hA hbA haA hba hc
     have ⟨hb_nP,ha_nQ⟩:p.1∉P∧p.2∉Q:=by unfold eT at hd;split_ifs at hd <;> simp_all
     have ⟨hCsub,hCc⟩:=qmp.mp hC;have hPE:P⊆(A.erase p.1).erase p.2:=fun x hx=>me.mpr ⟨fun h=>ha_nP (h ▸ hx),me.mpr ⟨fun h=>hb_nP (h ▸ hx),br.1 hx⟩⟩;have hQE:Q⊆(A.erase p.1).erase p.2:=fun x hx=>me.mpr ⟨fun h=>ha_nQ (h ▸ hx),me.mpr ⟨fun h=>hb_nQ (h ▸ hx),br.2.1 hx⟩⟩;have hr:Disjoint P C:=disjoint_right.mpr fun x hx hP=>(msd.mp (hCsub hx)).2 (mem_union_left _ hP);have ht:Disjoint Q C:=disjoint_right.mpr fun x hx hQ=>(msd.mp (hCsub hx)).2 (mem_union_right _ hQ)
     let V:=P∪C;let W:=Q∪C
     have d:V⊆(A.erase p.1).erase p.2:=union_subset hPE (hCsub.trans sds);have hv:W⊆(A.erase p.1).erase p.2:=union_subset hQE (hCsub.trans sds)
     have hw:#V=k - 1:=by
      have hPle:#P≤ k - 1:=hle_k;change #(P∪C)=k - 1;rw[cud hr,hCc];dsimp only;omega
     have hy:#W=#V:=by
      change #(Q∪C)=#(P∪C);rw[cud ht,cud hr,br.2.2.2.2.1]
     have hz:2*p.1+ ∑ x∈V,x=2*p.2+ ∑ x∈W,x:=by
      dsimp[V,W];rw[sum_union hr,sum_union ht];linear_combination br.2.2.2.1
     have e:p.1∉V:=fun h=>(me.mp (qme (d h))).1 rfl
     have haa:z0 A (insert p.1 V) p.1 p.2=true:=decide_eq_true ⟨W,fun x hx=>me.mpr ⟨(me.mp (hv hx)).1,qme (qme (hv hx))⟩,by rwa [erase_insert e],by rwa [erase_insert e]⟩
     have u:∃ W' ⊆(A.erase p.1).erase p.2,#W' =#V∧2*p.1+ ∑ x∈V,x=2*p.2+ ∑ x∈W',x:=⟨W,hv,hy,hz⟩;have hWeq:Classical.choose u=W:=vj hA
      ((ccs u).1.trans ((es _ _).trans (es _ _)))
      (hv.trans ((es _ _).trans (es _ _)))
      ((ccs u).2.1.trans hy.symm)
      (by linear_combination hz - (ccs u).2.2)
     refine ⟨⟨p,V⟩,msg.mpr ⟨hodd,mf.mpr ⟨qmp.mpr ⟨d,hw⟩,haa⟩⟩,?_⟩
     have hac:V\W=P:=by ext x;simp only[V,W,msd,mu];constructor;rintro ⟨h | h,hn⟩;exact h;exact absurd (oR h) hn;intro h;exact ⟨oL h,fun ho=>ho.elim (dl.mp br.2.2.1 h) (dl.mp hr h)⟩
     have had:W\V=Q:=by ext x;simp only[V,W,msd,mu];constructor;rintro ⟨h | h,hn⟩;exact h;exact absurd (oR h) hn;intro h;exact ⟨oL h,fun ho=>ho.elim (disjoint_right.mp br.2.2.1 h) (dl.mp ht h)⟩
     have hae:V∩W=C:=by ext x;simp only[V,W,mem_inter,mu];constructor;rintro ⟨h1 | h1,h2 | h2⟩;exact absurd h2 (dl.mp br.2.2.1 h1);exact h2;exact h1;exact h1;intro h;exact ⟨oR h,oR h⟩
     dsimp only;rw[hWeq,hac,had,hae])
    (fun ⟨p,V⟩ he=>by
     have ⟨hodd,hf⟩:=msg.mp he;have ⟨hVp,haa⟩:=mf.mp hf;have ⟨hbA,haA,hba⟩:=mo.mp hodd
     have u:∃ W⊆(A.erase p.1).erase p.2,#W=#V∧2*p.1+ ∑ x∈V,x=2*p.2+ ∑ x∈W,x:=by
      have d:=(qmp.mp hVp).1;have e:p.1∉V:=fun h=>(me.mp (qme (d h))).1 rfl;rcases of_decide_eq_true haa with ⟨W,hWA,hy,hz⟩;rw[erase_insert e] at hy hz
      have g:p.1∉W:=fun hbW=>by
       let m:ZMod M→ℕ:=fun z=>(if z∈W.erase p.1 then 1 else 0)+(if z=p.2 then 2 else 0)
       have j: ∑ z∈A,m z=#(insert p.1 V):=by
        rw[sad,show ∑ z∈A,(if z∈W.erase p.1 then 1 else 0)=#(W.erase p.1) by
         rw[sbl,Nat.cast_id];congr 1;ext z;simp only[mf,ari];exact fun h=>qme (hWA (qme h)),
         show ∑ z∈A,(if z=p.2 then 2 else 0)=2 by simp[haA],
         cem hbW,cin e]
        have:=cp.mpr ⟨p.1,hbW⟩;omega
       have l: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈insert p.1 V,z:=by
        have n: ∑ z∈A,(m z:ZMod M)*z=(∑ z∈A,if z∈W.erase p.1 then z else 0)+ ∑ z∈A,if z=p.2 then 2*z else 0:=by
         rw[← sad];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
        have o: ∑ z∈A,(if z∈W.erase p.1 then z else 0)= ∑ z∈W.erase p.1,z:=by
         rw[← sum_filter];congr 1;ext z;simp only[mf,ari];exact fun h=>qme (hWA (qme h))
        have q:=as2 W id hbW;dsimp[id] at q
        rw[n,o,show ∑ z∈A,(if z=p.2 then 2*z else 0)=2*p.2 by simp[haA],sum_insert e]
        linear_combination q - hz
       have s:=z1 hA (is2 hbA (d.trans ((es _ _).trans (es _ _)))) m j l p.2 haA;dsimp[m] at s;simp only[itt] at s;split_ifs at s <;> omega
      exact ⟨W,fun x hx=>me.mpr ⟨(me.mp (hWA hx)).1,me.mpr ⟨fun h=>g (h ▸ hx),qme (hWA hx)⟩⟩,hy,hz⟩
     dsimp only;rw[dif_pos u])
  rw[c];rw[sum_sigma];have hpt:∀ p∈A.offDiag,
   Finset.sum (((fE A p.1 p.2).filter fun row=>eT p.1 p.2 row=0∧#row.1≤ k - 1).sigma
    (fun row=>(((A.erase p.1).erase p.2)\(row.1∪row.2)).powersetCard (k - 1 - #row.1)))
    (fun ⟨row,_⟩=>w #row.1)=
   ((List.range (#A / 2+1)).map fun r=>
    if 1≤ r∧2*r+2≤#A then
     w r*#((fE A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=0)*
      iComb ((#A:Int) - 2 - 2*(r:Int)) ((k:Int) - 1 - (r:Int))
    else 0).sum:=by
   intro p hp;have ⟨hbA,haA,hba⟩:=mo.mp hp;rw[sum_sigma];have hag:∀ row∈(fE A p.1 p.2).filter (fun row=>eT p.1 p.2 row=0∧#row.1≤ k - 1),
    ((((A.erase p.1).erase p.2)\(row.1∪row.2)).powersetCard (k - 1 - #row.1)).sum (fun _ => w #row.1)=
    w #row.1*iComb ((#A:Int) - 2 - 2*(#row.1:Int)) ((k:Int) - 1 - (#row.1:Int)):=by
    intro row hrow;have ⟨hc,hd,hrk⟩:=mf.mp hrow;have br:=(v7 hA hinj hbA haA hba).1 row hc;have ⟨hb_nQ,ha_nP⟩:=vg hA hbA haA hba hc
    have ⟨hb_nP,ha_nQ⟩:p.1∉row.1∧p.2∉row.2:=by unfold eT at hd;split_ifs at hd <;> simp_all
    have hk:row.1∪row.2⊆(A.erase p.1).erase p.2:=union_subset
     (fun x hx=>me.mpr ⟨fun h=>ha_nP (h ▸ hx),me.mpr ⟨fun h=>hb_nP (h ▸ hx),br.1 hx⟩⟩)
     (fun x hx=>me.mpr ⟨fun h=>ha_nQ (h ▸ hx),me.mpr ⟨fun h=>hb_nQ (h ▸ hx),br.2.1 hx⟩⟩)
    have hcE:#((A.erase p.1).erase p.2)=#A - 2:=by
     rw[cem (me.mpr ⟨hba.symm,haA⟩),cem hbA];omega
    have hcs:#(((A.erase p.1).erase p.2)\(row.1∪row.2))=#A - 2 - 2*#row.1:=by
     have:=csa hk;rw[cud br.2.2.1,hcE,← br.2.2.2.2.1] at this;omega
    rw[sct,smul_eq_mul,card_powersetCard,hcs,mul_comm];congr 1;unfold iComb;by_cases hle':k - 1 - #row.1≤#A - 2 - 2*#row.1
    · have hok:¬(((#A:Int) - 2 - 2*(#row.1:Int))<0 || ((k:Int) - 1 - (#row.1:Int))<0 ||
       ((k:Int) - 1 - (#row.1:Int))>(#A:Int) - 2 - 2*(#row.1:Int))=true:=by
       simp only[qbot,dq,not_or];have:=br.2.2.2.2.2.2.2;omega
      rw[if_neg hok];congr 1 <;> omega
    · rw[Nat.choose_eq_zero_of_lt (by omega)]
      have hbad:(((#A:Int) - 2 - 2*(#row.1:Int))<0 || ((k:Int) - 1 - (#row.1:Int))<0 ||
       ((k:Int) - 1 - (#row.1:Int))>(#A:Int) - 2 - 2*(#row.1:Int))=true:=by
       simp only[qbot,dq];omega
      rw[if_pos hbad]
   rw[sum_congr rfl hag];have hal:(fE A p.1 p.2).filter (fun row=>eT p.1 p.2 row=0∧#row.1≤ k - 1)=
    (List.range (#A / 2+1)).toFinset.biUnion fun r=>
     (fE A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=0∧#row.1≤ k - 1:=by
    ext row;simp only[mf,mem_biUnion,List.mem_toFinset,List.mem_range];constructor
    · rintro ⟨hc,hd,hrk⟩;have br:=(v7 hA hinj hbA haA hba).1 row hc
      exact ⟨#row.1,by have:=br.2.2.2.2.2.2.2;omega,hc,rfl,hd,hrk⟩
    · rintro ⟨_,_,hc,_,hd,hrk⟩;exact ⟨hc,hd,hrk⟩
   conv_lhs=>rw[hal]
   rw[sum_biUnion (fun r1 _ r2 _ hne=>dl.mpr fun row h1 h2=>hne ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1)),
    List.sum_toFinset _ List.nodup_range]
   refine congrArg List.sum (mcl fun r _ => ?_)
   rw[sum_congr rfl (fun row hrow=>by rw[(mf.mp hrow).2.1]),sct,smul_eq_mul];by_cases haq:1≤ r∧2*r+2≤#A
   · rw[if_pos haq]
     by_cases hrk:r≤ k - 1
     · have ham:((fE A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=0∧#row.1≤ k - 1)=
        ((fE A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=0):=
        filter_congr fun row _ => ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,h.1.symm ▸ hrk⟩⟩
       rw[ham];ring
     · have han:iComb ((#A:Int) - 2 - 2*(r:Int)) ((k:Int) - 1 - (r:Int))=0:=by
        unfold iComb;rw[if_pos (by simp only[qbot,dq];omega)]
       rw[han];simp
   · rw[if_neg haq]
     have hemp:((fE A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=0∧#row.1≤ k - 1)=∅:=
      eq_empty_iff_forall_notMem.mpr fun row hrow=>by
       have ⟨hc,hrc,hd,_⟩:=mf.mp hrow;have br:=(v7 hA hinj hbA haA hba).1 row hc
       exact haq ⟨by have:=br.2.2.2.2.2.1;omega,by have:=br.2.2.2.2.2.2.2;omega⟩
     rw[hemp,card_empty,zero_mul]
  rw[sum_congr rfl hpt];have hap:∀ (L:List ℕ) (f:ZMod M×ZMod M→ℕ→ℕ),
   A.offDiag.sum (fun p=>(L.map (f p)).sum)=(L.map fun r=>A.offDiag.sum (fun p=>f p r)).sum:=fun L f=>by
   induction L with | nil=>simp | cons a tl ih=>simp only[qmc,qsc,sad,ih]
  rw[hap];refine congrArg List.sum (mcl fun r _ => ?_);split_ifs <;> [simp[vb,mul_sum,sum_mul,mul_assoc];simp]
 exact ⟨by
  have h1:=b (fun _ => 1);have hL:edges.sum (fun ⟨p,V⟩=>
   if h:∃ W⊆(A.erase p.1).erase p.2,#W=#V∧2*p.1+ ∑ x∈V,x=2*p.2+ ∑ x∈W,x
   then 1 else 0)=#edges:=by
   rw[card_eq_sum_ones];refine sum_congr rfl fun ⟨p,V⟩ he=>?_;have ⟨hodd,hf⟩:=msg.mp he;have ⟨hVp,haa⟩:=mf.mp hf;have ⟨hbA,haA,_⟩:=mo.mp hodd;have d:=(qmp.mp hVp).1;have e:p.1∉V:=fun h=>(me.mp (qme (d h))).1 rfl;rcases of_decide_eq_true haa with ⟨W,hWA,hy,hz⟩;rw[erase_insert e] at hy hz;have g:=w7 hA hbA haA d hWA hy hz;exact dif_pos ⟨W,fun x hx=>me.mpr ⟨(me.mp (hWA hx)).1,me.mpr ⟨fun h=>g (h ▸ hx),qme (hWA hx)⟩⟩,hy,hz⟩
  rw[← hL];simpa using h1,b id⟩
lemma wz {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 {k:ℕ} (hk1:1≤ k) (hkn:k≤#A - 1) :
 let edges:=A.offDiag.sigma fun p=>
  (((A.erase p.1).erase p.2).powersetCard (k - 1)).filter fun V=>z0 A (insert p.1 V) p.1 p.2=true;
 #A*(#A - 1)*Nat.choose (#A - 2) (k - 1)≤ v9 A k+v9 A (#A - k)+#edges:=by
 intro edges;have c:v9 A (#A - k)=A.offDiag.sum fun p=>
  #((((A.erase p.1).erase p.2).powersetCard (k - 1)).filter fun V=>
   ¬ v8 A p.1 (#A - k+1) (2*p.2+ ∑ x∈((A.erase p.1).erase p.2)\V,x)):=by
  unfold v9;refine (sum_bij (fun p _ => p.swap)
   (fun ⟨b,a⟩ hp=>by have ⟨h1,h2,h3⟩:=mo.mp hp;exact mo.mpr ⟨h2,h1,h3.symm⟩)
   (fun _ _ _ _ h=>Prod.swap_injective h)
   (fun ⟨a,b⟩ hp=>by have ⟨h1,h2,h3⟩:=mo.mp hp;exact ⟨(b,a),mo.mpr ⟨h2,h1,h3.symm⟩,rfl⟩)
   (fun ⟨b,a⟩ hp=>by
    have ⟨hbA,haA,hba⟩:=mo.mp hp
    have d:(A.erase a).erase b=(A.erase b).erase a:=by ext x;simp[and_left_comm]
    have e:#((A.erase b).erase a)=#A - 2:=by
     rw[cem (me.mpr ⟨hba.symm,haA⟩),cem hbA];omega
    refine card_bij (fun V _ => ((A.erase b).erase a)\V)
     (fun V hV=>by
      have ⟨hVp,hnu⟩:=mf.mp hV;have ⟨hVE,hVc⟩:=qmp.mp hVp;have f:V⊆(A.erase b).erase a:=hVE
      refine mf.mpr ⟨qmp.mpr ⟨by dsimp only[Prod.swap];rw[d];exact sds,
       by have g:=csa f;rw[hVc,e] at g;omega⟩,?_⟩
      dsimp only[Prod.swap] at hnu ⊢;exact hnu)
     (fun V1 h1 V2 h2 heq=>by
      have j:V1⊆(A.erase b).erase a:=(qmp.mp (mf.mp h1).1).1;have l:V2⊆(A.erase b).erase a:=(qmp.mp (mf.mp h2).1).1;rw[← Finset.sdiff_sdiff_eq_self j,← Finset.sdiff_sdiff_eq_self l,heq])
     (fun W hW=>by
      have ⟨hWp,hnu⟩:=mf.mp hW;have ⟨hWE,hWc⟩:=qmp.mp hWp;dsimp only[Prod.swap] at hWE hnu
      have n:W⊆(A.erase b).erase a:=by rwa [← d]
      refine ⟨((A.erase b).erase a)\W,mf.mpr ⟨qmp.mpr
       ⟨sds,by have g:=csa n;rw[hWc,e] at g;omega⟩,by dsimp only;rwa [Finset.sdiff_sdiff_eq_self n]⟩,
       Finset.sdiff_sdiff_eq_self n ⟩))).symm
 have o:#A*(#A - 1)*Nat.choose (#A - 2) (k - 1)=
  A.offDiag.sum fun p=>#(((A.erase p.1).erase p.2).powersetCard (k - 1)):=by
  rw[sum_congr rfl (fun p hp=>by
   have ⟨hbA,haA,hba⟩:=mo.mp hp;rw[card_powersetCard,cem (me.mpr ⟨hba.symm,haA⟩),cem hbA]),
   sct,smul_eq_mul,offDiag_card]
  congr 1;cases #A with | zero=>simp | succ m=>simp[Nat.mul_succ]
 rw[o,c,card_sigma]
 refine le_trans (sum_le_sum fun p hp=>?_) (by unfold v9;rw[← sad,← sad])
 · obtain ⟨b,a⟩:=p;have ⟨hbA,haA,hba⟩:=mo.mp hp
   set S:=((A.erase b).erase a).powersetCard (k - 1)
   have q:S⊆(S.filter fun V=>¬ v8 A a (k+1) (2*b+ ∑ x∈V,x))∪
    (S.filter fun V=>¬ v8 A b (#A - k+1) (2*a+ ∑ x∈((A.erase b).erase a)\V,x))∪
    (S.filter fun V=>z0 A (insert b V) b a=true):=fun V hV=>by
    simp only[mu,mf];by_cases h1:v8 A a (k+1) (2*b+ ∑ x∈V,x)
    · by_cases h2:v8 A b (#A - k+1) (2*a+ ∑ x∈((A.erase b).erase a)\V,x)
      · exact oR ⟨hV,wv hA hbA haA hba hk1 hkn hV h1 h2⟩
      · exact oL (oR ⟨hV,h2⟩)
    · exact oL (oL ⟨hV,h1⟩)
   exact (clc q).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
lemma ws {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 {k:ℕ} (hk2:2≤ k) (hkn:k≤#A - 1) :
 let edges:=A.offDiag.sigma fun p=>
  (((A.erase p.1).erase p.2).powersetCard (k - 1)).filter fun V=>z0 A (insert p.1 V) p.1 p.2=true;
 (k - 1)*v9 A k+
  edges.sum (fun ⟨p,V⟩=>
   if h:∃ W⊆(A.erase p.1).erase p.2,#W=#V∧2*p.1+ ∑ x∈V,x=2*p.2+ ∑ x∈W,x
   then #(V\Classical.choose h) else 0)≤
 (#A - k)*v9 A (k - 1):=by
 intro edges;have c:(#A - k)*v9 A (k - 1)=
  A.offDiag.sum fun p=>
   (((A.erase p.1).erase p.2).powersetCard (k - 1)).sum fun V=>
    #(V.filter fun u=>¬ v8 A p.2 k (2*p.1+ ∑ x∈V.erase u,x)):=by
  unfold v9;rw[mul_sum];refine sum_congr rfl fun ⟨b,a⟩ hp=>?_;have ⟨hbA,haA,hba⟩:=mo.mp hp
  set E:=(A.erase b).erase a
  have d:#E=#A - 2:=by
   rw[cem (me.mpr ⟨hba.symm,haA⟩),cem hbA];omega
  rw[show k - 1 - 1=k - 2 by omega,show k - 1+1=k by omega]
  calc (#A - k)*#((E.powersetCard (k - 2)).filter fun V' =>¬ v8 A a k (2*b+ ∑ x∈V',x))
      =((E.powersetCard (k - 2)).filter fun V' =>¬ v8 A a k (2*b+ ∑ x∈V',x)).sum fun V' =>#(E\V'):=by
        rw[sum_congr rfl (fun V' hV' =>show #(E\V')=#A - k by
              have e:=csa (qmp.mp (mf.mp hV').1).1;rw[(qmp.mp (mf.mp hV').1).2,d] at e;omega),
            sct,smul_eq_mul,mul_comm]
    _ = #(((E.powersetCard (k - 2)).filter fun V' =>¬ v8 A a k (2*b+ ∑ x∈V',x)).sigma fun V' =>E\V'):=(card_sigma _ _).symm
    _ = #((E.powersetCard (k - 1)).sigma fun V=>V.filter fun u=>¬ v8 A a k (2*b+ ∑ x∈V.erase u,x)):=
        card_bij (fun ⟨V',u⟩ _ => ⟨insert u V',u⟩)
          (fun ⟨V',u⟩ h=>by
            have ⟨hV'f,hu⟩:=msg.mp h;have ⟨hV'p,hnu⟩:=mf.mp hV'f;have ⟨hV'E,hV'c⟩:=qmp.mp hV'p;have ⟨huE,hu_nV' ⟩:=msd.mp hu
            exact msg.mpr ⟨qmp.mpr ⟨is2 huE hV'E,by rw[cin hu_nV',hV'c];omega⟩,
              mf.mpr ⟨mem_insert_self u V',by rwa [erase_insert hu_nV']⟩⟩)
          (fun ⟨V1,u1⟩ h1 ⟨V2,u2⟩ h2 heq=>by
            have f:u1=u2:=eq_of_heq (Sigma.mk.inj heq).2;have hI:insert u1 V1=insert u2 V2:=(Sigma.mk.inj heq).1;subst f;have g:=(msd.mp (msg.mp h1).2).2;have j:=(msd.mp (msg.mp h2).2).2
            have:V1=V2:=by have:=congrArg (fun T=>T.erase u1) hI;rwa [erase_insert g,erase_insert j] at this
            subst this;rfl)
          (fun ⟨V,u⟩ h=>by
            have ⟨hVp,huf⟩:=msg.mp h;have ⟨n,hVc⟩:=qmp.mp hVp;have ⟨huV,hnu⟩:=mf.mp huf;exact ⟨⟨V.erase u,u⟩,msg.mpr ⟨mf.mpr ⟨qmp.mpr
              ⟨(es _ _).trans n,by rw[cem huV,hVc];omega⟩,hnu⟩,
              msd.mpr ⟨n huV,Finset.notMem_erase u V⟩⟩,by simp[insert_erase huV]⟩)
    _ = _:=card_sigma _ _
 rw[c];have l:(k - 1)*v9 A k+
  edges.sum (fun ⟨p,V⟩=>
   if h:∃ W⊆(A.erase p.1).erase p.2,#W=#V∧2*p.1+ ∑ x∈V,x=2*p.2+ ∑ x∈W,x
   then #(V\Classical.choose h) else 0)=
  A.offDiag.sum fun p=>
   (((A.erase p.1).erase p.2).powersetCard (k - 1)).sum fun V=>
    (if ¬ v8 A p.2 (k+1) (2*p.1+ ∑ x∈V,x) then k - 1 else 0)+
    (if h:∃ W⊆(A.erase p.1).erase p.2,#W=#V∧2*p.1+ ∑ x∈V,x=2*p.2+ ∑ x∈W,x
     then #(V\Classical.choose h) else 0):=by
  rw[sum_sigma];unfold v9;rw[mul_sum,← sad];refine sum_congr rfl fun ⟨b,a⟩ hp=>?_;rw[sad];congr 1
  · rw[← sum_filter (s:=((A.erase b).erase a).powersetCard (k - 1)),sct,smul_eq_mul,mul_comm]
  · rw[sum_filter]
    refine sum_congr rfl fun V hV=>?_;dsimp only;split_ifs with hadj hW hW2
    · rfl
    · exfalso;apply hW
      have n:=(qmp.mp hV).1;have o:b∉V:=fun h=>(me.mp (qme (n h))).1 rfl;rcases of_decide_eq_true hadj with ⟨W,hWA,hWc,hWs⟩;rw[erase_insert o] at hWc hWs;have ⟨hbA,haA,_⟩:=mo.mp hp;have q:=w7 hA hbA haA n hWA hWc hWs;exact ⟨W,fun x hx=>me.mpr ⟨(me.mp (hWA hx)).1,me.mpr ⟨fun h=>q (h ▸ hx),qme (hWA hx)⟩⟩,hWc,hWs⟩
    · exfalso;apply hadj
      rcases hW2 with ⟨W,hWE,hWc,hWs⟩;have n:=(qmp.mp hV).1;have o:b∉V:=fun h=>(me.mp (qme (n h))).1 rfl
      exact decide_eq_true ⟨W,fun x hx=>me.mpr ⟨(me.mp (hWE hx)).1,qme (qme (hWE hx))⟩,by rwa [erase_insert o],by rwa [erase_insert o]⟩
    · rfl
 rw[l];refine sum_le_sum fun ⟨b,a⟩ hp=>sum_le_sum fun V hV=>?_;have ⟨hbA,haA,_⟩:=mo.mp hp;have ⟨n,hVc⟩:=qmp.mp hV;by_cases hu:v8 A a (k+1) (2*b+ ∑ x∈V,x)
 · rw[if_neg (not_not.mpr hu),za0]
   split_ifs with hW
   · have ⟨hWE,hWc,hWs⟩:=ccs hW;refine clc fun u hu' =>mf.mpr ⟨(msd.mp hu').1,?_⟩
     have:=wi hA haA n hWE hWc hWs hu';rwa [hVc,show k - 1+1=k by omega] at this
   · exact Nat.zero_le _
 · rw[if_pos hu]
   have r:V.filter (fun u=>¬ v8 A a k (2*b+ ∑ x∈V.erase u,x))=V:=
    filter_true_of_mem fun u huV ⟨m,hm,ha1,hz⟩=>hu
     ⟨vf m u,by have:=vZ hm ((es _ _).trans (es _ _) (n huV));exact this,
      by unfold vf;split_ifs <;> omega,
      by rw[w1 ((es _ _).trans (es _ _) (n huV)),hz];have hs:=as2 V id huV;dsimp[id] at hs;linear_combination hs⟩
   have t:¬ ∃ W⊆(A.erase b).erase a,#W=#V∧2*b+ ∑ x∈V,x=2*a+ ∑ x∈W,x:=by
    rintro ⟨W,hWE,hWc,hWs⟩
    have ⟨hw,h2a,hws⟩:=vk haA (hWE.trans ((es _ _).trans (es _ _)))
    rw[hWc,hVc,show k - 1+2=k+1 by omega] at hw
    exact hu ⟨va a W,hw,by linarith [h2a],hws.trans hWs.symm⟩
   rw[dif_neg t,add_zero,r,hVc]
private noncomputable def v3 {M:ℕ} (A:Finset (ZMod M)) (m j:ℤ):Finset (ZMod M×ZMod M):=
 A.offDiag.filter fun p=>mT A p.1 p.2=m∧pJ A p.1 p.2=j
private noncomputable def v6 {M:ℕ} (A:Finset (ZMod M)) (p:ZMod M×ZMod M) (t r:ℕ):ℚ:=
 ∑ row∈(hX A p.1 p.2).filter (fun row=>#row.1=r∧eT p.1 p.2 row=t),
  (1:ℚ) / (4:ℚ)^r
lemma vK {M:ℕ} {A:Finset (ZMod M)} {p:ZMod M×ZMod M}
 {row:SRow (ZMod M)} :
 row∈hX A p.1 p.2↔row.swap∈hX A p.2 p.1:=by
 constructor
 · intro hr;have ⟨hfe,hge2⟩:=mf.mp hr;have ⟨hpr,hdis,hne,hlen,hsum⟩:=mf.mp hfe;have ⟨h1,h2⟩:=mem_product.mp hpr
   have a:row.2.Nonempty:=cp.mp (by rw[← hlen];exact cp.mpr hne)
   exact mf.mpr ⟨mf.mpr ⟨mem_product.mpr ⟨h2,h1⟩,
    hdis.symm,a,hlen.symm,hsum.symm⟩,by change 2≤#row.2;rw[← hlen];exact hge2⟩
 · intro hr;have ⟨hfe,hge2⟩:=mf.mp hr;have ⟨hpr,hdis,hne,hlen,hsum⟩:=mf.mp hfe;have ⟨h1,h2⟩:=mem_product.mp hpr;dsimp[Prod.swap] at h1 h2 hdis hne hlen hsum hge2
   have a:row.1.Nonempty:=cp.mp (by rw[← hlen];exact cp.mpr hne)
   exact mf.mpr ⟨mf.mpr ⟨mem_product.mpr ⟨h2,h1⟩,
    hdis.symm,a,hlen.symm,hsum.symm⟩,by change 2≤#row.1;rw[← hlen];exact hge2⟩
lemma w8 {M:ℕ} [DecidableEq (ZMod M)] (p:ZMod M×ZMod M) (row:SRow (ZMod M)) :
 eT p.2 p.1 row.swap=eT p.1 p.2 row:=by
 unfold eT;dsimp[Prod.swap];omega
lemma wq {M:ℕ} {A:Finset (ZMod M)} (p:ZMod M×ZMod M) :
 ∑ row∈hX A p.swap.1 p.swap.2,(1:ℚ) / (4:ℚ)^#row.1=
 ∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1:=by
 refine (sum_bij (fun row _ => row.swap)
  (fun row hrow=>(vK (p:=p)).mp hrow)
  (fun _ _ _ _ h=>Prod.swap_injective h)
  (fun row hrow=>⟨row.swap,(vK (p:=p.swap)).mp hrow,Prod.swap_swap row⟩)
  (fun row hrow=>by
   have hl:=(mf.mp (mf.mp hrow).1).2.2.2.1;change (1:ℚ) / (4:ℚ)^#row.1=(1:ℚ) / (4:ℚ)^#row.2;rw[hl])).symm
lemma we {M:ℕ} (A:Finset (ZMod M)) (p:ZMod M×ZMod M) (t r:ℕ) :
 v6 A p.swap t r=v6 A p t r:=by
 unfold v6;refine sum_bij (fun row _ => row.swap)
  (fun row hrow=>by
   have ⟨hh,hcard,ht⟩:=mf.mp hrow;have a:=vK.mp hh;have hl:=(mf.mp (mf.mp hh).1).2.2.2.1
   refine mf.mpr ⟨by simpa using a,?_,?_⟩
   · change #row.2=r;rw[← hl];exact hcard
   · rw[show eT p.1 p.2 row.swap=eT p.2 p.1 row by
      simpa using w8 p.swap row];exact ht)
  (fun _ _ _ _ h=>Prod.swap_injective h)
  (fun row hrow=>by
   have ⟨hh,hcard,ht⟩:=mf.mp hrow;have a:=vK.mp hh;have hl:=(mf.mp (mf.mp hh).1).2.2.2.1;refine ⟨row.swap,mf.mpr ⟨a,?_,?_⟩,rfl⟩
   · change #row.2=r;rw[← hl];exact hcard
   · change eT p.2 p.1 row.swap=t;rw[w8];exact ht)
  (fun _ _ => rfl)
lemma wc {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {m j:ℤ} (hj:1≤ j) :
 #(v3 A m j)=2*#(oP A m j):=by
 let S1:=oP A m j
 let S2:=(v3 A m j).filter fun p=>¬ (oA A p.1 p.2).Nonempty
 have c:#(v3 A m j)=#S1+#S2:=by
  have d:S1=(v3 A m j).filter fun p=>(oA A p.1 p.2).Nonempty:=by
   ext p;simp[S1,oP,v3,and_assoc]
  rw[d];exact (card_filter_add_card_filter_not _).symm
 have e:#S2=#S1:=by
  refine card_bij (fun p _ => p.swap)
   (fun ⟨b,a⟩ hp=>by
    have ⟨hpMJ,l⟩:=mf.mp hp;have ⟨hodd,hm,hpj⟩:=mf.mp hpMJ;have ⟨hbA,haA,hba⟩:=mo.mp hodd
    have f:(oA A a b).Nonempty:=by
     by_contra hno
     have g:oA A b a=∅:=nne2.mp l;have k:oA A a b=∅:=nne2.mp hno;unfold pJ at hpj;simp[g,k] at hpj;omega
    refine mf.mpr ⟨mo.mpr ⟨haA,hbA,hba.symm⟩,?_,?_,f⟩
    · dsimp[Prod.swap];rw[vx hA hinj hbA haA hba];exact hm
    · dsimp[Prod.swap];rw[vz];exact hpj)
   (fun _ _ _ _ h=>Prod.swap_injective h)
   (fun ⟨a,b⟩ hp=>by
    have ⟨hodd,hm,hpj,f⟩:=mf.mp hp;have ⟨haA,hbA,hab⟩:=mo.mp hodd
    have l:¬ (oA A b a).Nonempty:=fun h1=>by
     unfold pJ at hpj;rw[if_pos ⟨f,h1⟩] at hpj;omega
    refine ⟨(b,a),mf.mpr ⟨mf.mpr
     ⟨mo.mpr ⟨hbA,haA,hab.symm⟩,?_,?_⟩,l⟩,rfl⟩
    · rw[vx hA hinj haA hbA hab];exact hm
    · rw[vz];exact hpj)
 rw[c,e,two_mul]
lemma wy {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {m j:ℤ} (hj:1≤ j) (t r:ℕ) :
 ∑ p∈v3 A m j,v6 A p t r=2* ∑ p∈oP A m j,v6 A p t r:=by
 let S1:=oP A m j
 let S2:=(v3 A m j).filter fun p=>¬ (oA A p.1 p.2).Nonempty
 have hpart: ∑ p∈v3 A m j,v6 A p t r=
  (∑ p∈S1,v6 A p t r)+ ∑ p∈S2,v6 A p t r:=by
  have c:S1=(v3 A m j).filter fun p=>(oA A p.1 p.2).Nonempty:=by
   ext p;simp[S1,oP,v3,and_assoc]
  rw[c];exact (sum_filter_add_sum_filter_not _ _ _).symm
 have hbij: ∑ p∈S2,v6 A p t r= ∑ p∈S1,v6 A p t r:=by
  refine sum_bij (fun p _ => p.swap)
   (fun ⟨b,a⟩ hp=>by
    have ⟨hpMJ,g⟩:=mf.mp hp;have ⟨hodd,hm,hpj⟩:=mf.mp hpMJ;have ⟨hbA,haA,hba⟩:=mo.mp hodd
    have d:(oA A a b).Nonempty:=by
     by_contra hno
     have e:oA A b a=∅:=nne2.mp g;have f:oA A a b=∅:=nne2.mp hno;unfold pJ at hpj;simp[e,f] at hpj;omega
    refine mf.mpr ⟨mo.mpr ⟨haA,hbA,hba.symm⟩,?_,?_,d⟩
    · dsimp[Prod.swap];rw[vx hA hinj hbA haA hba];exact hm
    · dsimp[Prod.swap];rw[vz];exact hpj)
   (fun _ _ _ _ h=>Prod.swap_injective h)
   (fun ⟨a,b⟩ hp=>by
    have ⟨hodd,hm,hpj,d⟩:=mf.mp hp;have ⟨haA,hbA,hab⟩:=mo.mp hodd
    have g:¬ (oA A b a).Nonempty:=fun h1=>by
     unfold pJ at hpj;rw[if_pos ⟨d,h1⟩] at hpj;omega
    refine ⟨(b,a),mf.mpr ⟨mf.mpr
     ⟨mo.mpr ⟨hbA,haA,hab.symm⟩,?_,?_⟩,g⟩,rfl⟩
    · rw[vx hA hinj haA hbA hab];exact hm
    · rw[vz];exact hpj)
   (fun p _ => (we A p t r).symm)
 linarith
lemma vL {M:ℕ} {A:Finset (ZMod M)} {m j:ℤ} (hj:1≤ j)
 {p:ZMod M×ZMod M} (hp:p∈oP A m j) :
 #(oA A p.1 p.2)=j.toNat∧oA A p.2 p.1=∅:=by
 have ⟨_,_,hpj,hne1⟩:=mf.mp hp
 have a:¬ (oA A p.2 p.1).Nonempty:=fun h2=>by
  unfold pJ at hpj;rw[if_pos ⟨hne1,h2⟩] at hpj;omega
 have b:oA A p.2 p.1=∅:=nne2.mp a;unfold pJ at hpj;rw[if_neg (fun h=>a h.2),b,card_empty,Nat.cast_zero,add_zero] at hpj
 exact ⟨by omega,b⟩
lemma wp {M:ℕ} (hM:0< M) {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 {j:ℕ} (hj2:2≤ j) (hHc:#(oA A b a)=j) :
 ∑ r∈(hX A b a).filter (fun r=>a∉r.2),(1:ℚ) / (4:ℚ)^#r.1≤
  1 / (2:ℚ)^(j+2):=by
 let H:=oA A b a
 let Fne:=(hX A b a).filter fun r=>a∉r.2
 have c:Fne⊆fE A b a:=(fsu _ _).trans (fsu _ _);have d:=(v7 hA hinj hbA haA hba).2.1
 have e:∀ r∈Fne,r.1⊆A∧r.2⊆A∧Disjoint r.1 r.2:=fun r hr=>by
  have b_:=(v7 hA hinj hbA haA hba).1 r (c hr);exact ⟨b_.1,b_.2.1,b_.2.2.1⟩
 have f:z3 Fne:=fun r1 h1 r2 h2 hne=>d r1 (c h1) r2 (c h2) hne;have hH:∀ r∈Fne,H⊆r.2:=fun r hr=>
  (vm hA hbA haA hba (c hr)).1.resolve_left (mf.mp hr).2
 have h:=za e f fun r hr=>
  dl.mpr fun x hx1 hxH=>dl.mp (e r hr).2.2 hx1 (hH r hr hxH)
 have k: ∑ r∈Fne,(1:ℚ) / (4:ℚ)^#r.1=
  (1 / (2:ℚ)^j)* ∑ g∈Fne.image (fun r=>(r.1,r.2\H)),z4 g:=by
  rw[sum_image h.1,mul_sum];refine sum_congr rfl fun r hr=>?_;have hl:=((v7 hA hinj hbA haA hba).1 r (c hr)).2.2.2.2.1;have hc:=csa (hH r hr);rw[hHc] at hc;unfold z4;dsimp only
  have hp:(4:ℚ)^#r.1=(2:ℚ)^(2*#r.1):=by rw[show (4:ℚ)=2^2 by norm_num,← pow_mul]
  rw[hp,show 2*#r.1=j+(#r.1+#(r.2\H)) by omega,pow_add];field_simp
 rw[k];have hperm:=vQ hM sds hA hinj h.2.1 h.2.2
 have l: ∑ g∈Fne.image (fun r=>(r.1,r.2\H)),z4 g≤1 / 4:=by
  calc _≤ ∑ g∈Fne.image (fun r=>(r.1,r.2\H)),(1 / 4:ℚ)*z5 g:=
        sum_le_sum fun g hg=>by
          rw[z7];rcases mi.mp hg with ⟨r,hr,rfl⟩;have hl:=((v7 hA hinj hbA haA hba).1 r (c hr)).2.2.2.2.1;have hc:=csa (hH r hr);rw[hHc] at hc
          have hbr:=zc hj2 (by omega:j≤#r.1)
          have hrc:0≤ z5 (r.1,r.2\H):=by unfold z5;positivity
          dsimp only;rw[show #(r.2\H)=#r.1 - j by omega];nlinarith
    _ = (1 / 4:ℚ)* ∑ g∈Fne.image (fun r=>(r.1,r.2\H)),z5 g:=(mul_sum _ _ _).symm
    _≤1 / 4:=by linarith
 calc (1 / (2:ℚ)^j)* ∑ g∈Fne.image (fun r=>(r.1,r.2\H)),z4 g
     ≤(1 / (2:ℚ)^j)*(1 / 4):=mul_le_mul_of_nonneg_left l (by positivity)
   _ = 1 / (2:ℚ)^(j+2):=by rw[pow_add];norm_num;ring
lemma vJ {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 {row:SRow (ZMod M)} (hr:row∈hX A b a)
 (hm:mT A b a=-1∨mT A b a=0) :
 v5 #A (mT A b a) (pJ A b a) (eT b a row) #row.1=true:=by
 have ⟨hfe,hge2⟩:=mf.mp hr;have ⟨hpr,hdis,_,hlen,hsum⟩:=mf.mp hfe;have c:=mpw.mp (mem_product.mp hpr).1;have d:=mpw.mp (mem_product.mp hpr).2;have ⟨hb_nQ,ha_nP⟩:=vg hA hbA haA hba hfe
 set t:=eT b a row
 set r:=#row.1
 have e:t≤2:=by dsimp[t];unfold eT;split_ifs <;> omega
 have f:2*r+2 - t≤#A:=by
  let U:=row.1∪row.2∪{b,a}
  have g:U⊆A:=fun z hz=>by
   simp only[U,mu,mn,ms] at hz;rcases hz with (h | h) | rfl | rfl
   · exact c h
   · exact d h
   · exact hbA
   · exact haA
  have j:#U=2*r+2 - t:=by
   have k:#(row.1∪row.2)=2*r:=by
    rw[cud hdis,← hlen];omega
   have l:#({b,a}\(row.1∪row.2))=2 - t:=by
    dsimp[t];unfold eT;by_cases h1:b∈row.1 <;> by_cases h2:a∈row.2
    · have he:({b,a}\(row.1∪row.2))=∅:=by ext z;simp[h1,h2];rintro (rfl | rfl) <;> simp[h1,h2]
      simp[h1,h2,he]
    · have he:({b,a}\(row.1∪row.2))={a}:=by
       ext z;simp only[msd,mn,ms,mu,not_or]
       constructor
       · rintro ⟨rfl | rfl,hn1,_⟩;exact absurd h1 hn1;rfl
       · rintro rfl;exact ⟨oR rfl,ha_nP,h2⟩
      simp[h1,h2,he]
    · have he:({b,a}\(row.1∪row.2))={b}:=by
       ext z;simp only[msd,mn,ms,mu,not_or]
       constructor
       · rintro ⟨rfl | rfl,_,hn2⟩;rfl;exact absurd h2 hn2
       · rintro rfl;exact ⟨oL rfl,h1,hb_nQ⟩
      simp[h1,h2,he]
    · have he:({b,a}\(row.1∪row.2))={b,a}:=by
       ext z;simp only[msd,mn,ms,mu,not_or]
       constructor
       · exact fun h=>h.1
       · rintro (rfl | rfl);exact ⟨oL rfl,h1,hb_nQ⟩;exact ⟨oR rfl,ha_nP,h2⟩
      simp[h1,h2,he,card_pair hba]
   have m:U=(row.1∪row.2)∪({b,a}\(row.1∪row.2)):=by
    ext z;simp[U]
   rw[m,cud disjoint_sdiff_self_right,k,l];omega
  rw[← j];exact clc g
 have n:¬ (t=0∧(pJ A b a=-2∨r<(pJ A b a).toNat∨(mT A b a=0∧pJ A b a=1))):=by
  rintro ⟨hv,hcases⟩
  have o:b∉row.1:=by dsimp[t] at hv;unfold eT at hv;split_ifs at hv <;> first | omega | assumption
  have p:a∉row.2:=by dsimp[t] at hv;unfold eT at hv;split_ifs at hv <;> first | omega | assumption
  have ⟨hE1a,hE1b⟩:=vm hA hbA haA hba hfe;have q:oA A b a⊆row.2:=hE1a.resolve_left p;have s:oA A a b⊆row.1:=hE1b.resolve_left o;rcases hcases with hj2 | hrl | ⟨hm0,hj1⟩
  · unfold pJ at hj2
    split_ifs at hj2 with hboth
    · have:=(vT hA hbA haA hba hboth.1 hboth.2).2.2.2 row hfe
      rcases this with h | h <;> contradiction
    · omega
  · have hle:(pJ A b a).toNat≤ r:=by
     unfold pJ;split_ifs with hboth
     · simp
     · push Not at hboth
       by_cases h1:(oA A b a).Nonempty
       · have v:oA A a b=∅:=hboth h1;rw[v,card_empty,Nat.cast_zero,add_zero]
         have:=clc q;omega
       · have w:oA A b a=∅:=nne2.mp h1;rw[w,card_empty,Nat.cast_zero,za0]
         have:=clc s;omega
    omega
  ·
   have y:(mE A b a).Nonempty:=by
    unfold mT at hm0
    by_contra hno;rw[dif_neg hno] at hm0;omega
   let r0:=Classical.choose y
   have ha:r0∈mE A b a:=ccs y
   have hc:eT b a r0=0:=by
    unfold mT at hm0;rw[dif_pos y] at hm0;exact_mod_cast hm0
   have ⟨hr0_f,hr0_c⟩:=mf.mp ha;have hd:=(mf.mp hr0_f).2.2.2.1
   have hf:r0≠ row:=fun h=>by rw[h] at hr0_c;omega
   have ⟨hc1,hc2⟩:=(v7 hA hinj hbA haA hba).2.1 r0 hr0_f row hfe hf;rcases ce1.mp hr0_c with ⟨x0,hx0⟩;rcases ce1.mp (hd.symm.trans hr0_c) with ⟨y0,hy0⟩;rcases hc1 with ⟨z1,hz1⟩;rcases hc2 with ⟨z2,hz2⟩
   have hg:x0∈row.2:=by
    have:=mem_inter.mp hz1;rw[hx0,ms] at this;exact this.1 ▸ this.2
   have hh:y0∈row.1:=by
    have:=mem_inter.mp hz2;rw[hy0,ms] at this;exact this.2 ▸ this.1
   have hi:b∉r0.1:=by unfold eT at hc;split_ifs at hc <;> first | omega | assumption
   have hj:a∉r0.2:=by unfold eT at hc;split_ifs at hc <;> first | omega | assumption
   have ⟨h0a,h0b⟩:=vm hA hbA haA hba hr0_f;have hk:=h0a.resolve_left hj;have hl:=h0b.resolve_left hi
   have hor:(oA A b a).Nonempty∨(oA A a b).Nonempty:=by
    by_cases hb':(oA A b a).Nonempty∧(oA A a b).Nonempty
    · exact oL hb'.1
    · by_cases hs:(oA A b a).Nonempty
      · exact oL hs
      · by_cases ht:(oA A a b).Nonempty
        · exact oR ht
        · unfold pJ at hj1;simp[nne2.mp hs,nne2.mp ht] at hj1
   rcases hor with ⟨u,hu⟩ | ⟨u,hu⟩
   · have huy:u=y0:=ms.mp (hy0 ▸ hk hu);exact dl.mp hdis (huy ▸ hh) (q hu)
   · have hux:u=x0:=ms.mp (hx0 ▸ hl hu);exact dl.mp hdis (s hu) (hux ▸ hg)
 unfold v5;by_cases hv:t=0
 · simp only[hv,beq_self_eq_true,Bool.true_and,qba,qbot,Bool.not_eq_true',
    Bool.eq_false_iff,beq_iff_eq,dq]
   refine ⟨⟨⟨⟨by rcases hm with h | h <;> simp[h],by omega⟩,hge2⟩,by simpa[hv] using f⟩,?_⟩;intro h;simp only[qbot,qba,beq_iff_eq,dq] at h;rcases h with (h | h) | ⟨hm0,hj1⟩
   · exact n ⟨hv,oL h⟩
   · exact n ⟨hv,oR (oL (by omega))⟩
   · exact n ⟨hv,oR (oR ⟨hm0,hj1⟩)⟩
 · simp only[show (t== 0)=false from beq_false_of_ne hv,Bool.false_and,Bool.not_false,
    Bool.and_true,qba,qbot,beq_iff_eq,dq]
   exact ⟨⟨⟨by rcases hm with h | h <;> simp[h],e⟩,hge2⟩,f⟩
lemma vB {α:Type*} (L:List α) (f:α→ℚ) (init:ℚ) :
 L.foldl (fun acc x=>acc+f x) init=init+(L.map f).sum:=by
 induction L generalizing init with
 | nil=>simp
 | cons a tl ih=>simp only[List.foldl_cons,qmc,qsc,ih];ring
lemma vt {α:Type*} (L:List α) (p:α→ Bool) (f:α→ℚ) (init:ℚ) :
 L.foldl (fun acc x=>if p x then acc+f x else acc) init=
  init+(L.map fun x=>if p x then f x else 0).sum:=by
 induction L generalizing init with
 | nil=>simp
 | cons a tl ih=>simp only[List.foldl_cons,qmc,qsc,ih];split_ifs <;> ring
lemma wd {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (t:ℕ) :
 vb A t 1=#(A.offDiag.filter fun p=>mT A p.1 p.2=(t:ℤ)):=by
 unfold vb;rw[card_eq_sum_ones,sum_filter];refine sum_congr rfl fun ⟨b,a⟩ hp=>?_;have ⟨hbA,haA,hba⟩:=mo.mp hp;have c:=(v7 hA hinj hbA haA hba).2.2;have d:(fE A b a).filter (fun row=>#row.1=1∧eT b a row=t)=
  (mE A b a).filter fun row=>eT b a row=t:=by
  ext row;simp[mE,and_assoc]
 rw[d];unfold mT;by_cases f:(mE A b a).Nonempty
 · rw[dif_pos f]
   set r0:=Classical.choose f
   have e:mE A b a={r0}:=
    ext fun r=>⟨fun hr=>ms.mpr (card_le_one.mp c r hr _ (ccs f)),
     fun hr=>ms.mp hr ▸ ccs f⟩
   have hc:#((mE A b a).filter fun row=>eT b a row=t)=
    if eT b a r0=t then 1 else 0:=by
    rw[e,Finset.filter_singleton];split_ifs <;> simp
   rw[hc];by_cases ht:eT b a r0=t
   · rw[if_pos ht,if_pos (by exact_mod_cast ht)]
   · rw[if_neg ht,if_neg (by intro h;exact ht (by exact_mod_cast h))]
 · rw[dif_neg f,nne2.mp f,Finset.filter_empty,card_empty]
   have:(-1:ℤ)≠(t:ℤ):=by omega
   simp[this]
lemma wD {n k:ℕ} (hk1:1≤ k) (hkn:k≤ n - 1) :
 Nat.choose (n - 2) (n - k - 1)=Nat.choose (n - 2) (k - 1):=by
 have h:=Nat.choose_symm (n:=n - 2) (k:=k - 1) (by omega)
 rwa [show n - 2 - (k - 1)=n - k - 1 by omega] at h
lemma wG {n s:ℕ} (hs2:2≤ s) (hsn:s≤ n) :
 Nat.choose (n - 1) (s - 2)*(n - (s - 1))=(n - 1)*Nat.choose (n - 2) (s - 2):=by
 have h:=Nat.add_one_mul_choose_eq (n - 2) (s - 2)
 have h':(n - 1)*Nat.choose (n - 2) (s - 2)=Nat.choose (n - 1) (s - 1)*(s - 1):=by
  rw[show n - 2+1=n - 1 by omega,show s - 2+1=s - 1 by omega] at h;exact h
 have h2:=Nat.choose_succ_right_eq (n - 1) (s - 2)
 rw[show s - 2+1=s - 1 by omega,show n - 1 - (s - 2)=n - (s - 1) by omega] at h2;linarith
lemma wA {n k:ℕ} (hk2:2≤ k) (hkn:k≤ n - 1) :
 (k - 1)*Nat.choose (n - 2) (k - 1)=(n - k)*Nat.choose (n - 2) (k - 2):=by
 have h:=Nat.choose_succ_right_eq (n - 2) (k - 2)
 rw[show k - 2+1=k - 1 by omega,show n - 2 - (k - 2)=n - k by omega] at h;linarith
lemma vY (L:List ℕ) (f g:ℕ→ℚ)
 (h:∀ x∈L,f x≤ g x):(L.map f).sum≤(L.map g).sum:=by
 induction L with
 | nil=>simp
 | cons x tl ih=>
  simp only[qmc,qsc]
  exact add_le_add (h x (by simp)) (ih fun y hy=>h y (by simp[hy]))
private noncomputable def mV {M:ℕ} [NeZero M] (A:Finset (ZMod M)) (hFix uWin:ℕ):MedVars:=
 let n:=#A
 let d:=medD n
 let c6:=(univ:Finset (ZMod M)).filter fun c=>#(dom A c)=6
 {n:=n
  hFix:=hFix
  uWin:=uWin
  p:=fun m j=>(#(v3 A m j):ℚ) / (2*(d:ℚ))
  T:=(tS A:ℚ) / (d:ℚ)
  H:=(#c6:ℚ)
  x:=fun m j t r=>(∑ p∈v3 A m j,v6 A p t r) / (2*(d:ℚ))
  rho:=(M:ℚ) / (mN n:ℚ)
  U:=fun s=>(#(lK A s):ℚ) / (mN n:ℚ)
  Z:=fun s x y=>(zCount A s x y:ℚ) / (mN n:ℚ)
  v:=fun s x=>(vl A s x:ℚ) / ((n:ℚ)*(mN n:ℚ))
  q:=fun k=>(v9 A k:ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ))}
set_option maxHeartbeats 1200000 in
lemma wf {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 (hlo:6≤#A) (hhi:#A≤99) (hFix uWin:ℕ)
 (hT_B2:tS A≤#(oP A 1 2))
 (hB4_V4:#(oP A 1 4)≤#(oP A (-1) 4))
 (h2T_V4:2*tS A≤3*(#(oP A (-1) 4) - #(oP A 1 4)))
 (hE9_prop:∀ j:ℕ,2≤ j→ j≤4→
  ∑ p∈oP A (-1) j,∑ r∈(hX A p.1 p.2).filter (fun r=>eT p.1 p.2 r=0),
   (1:ℚ) / (4:ℚ)^#r.1≤
  (1 / (2:ℚ)^(j+2))*((#(oP A (-1) j):ℚ) - (#(oP A 1 j):ℚ)+
   if j=2 then (tS A:ℚ) else 0))
 (hVp_ori:∀ m j:ℤ,1≤ j→(mV A hFix uWin).p m j=(#(oP A m j):ℚ) / (medD #A:ℚ))
 (hVx_ori:∀ m j:ℤ,1≤ j→∀ t r:ℕ,
  (mV A hFix uWin).x m j t r=(∑ p∈oP A m j,v6 A p t r) / (medD #A:ℚ))
 (hsumF_eq_ori:∀ m j:ℤ,(m=-1∨m=0)→1≤ j→
  [0,1,2].foldl (fun acc t=>
   (List.range (#A / 2+1)).foldl (fun a r=>
    if v5 #A m j t r then a+(mV A hFix uWin).x m j t r else a) acc) 0=
  (∑ p∈oP A m j,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1) / (medD #A:ℚ))
 (hsumM2_eq:∀ m j:ℤ,(m=-1∨m=0)→
  (16:ℚ)*((if v5 #A m j 0 2 then (mV A hFix uWin).x m j 0 2 else 0)+
   (if v5 #A m j 1 2 then (mV A hFix uWin).x m j 1 2 else 0)+
   (if v5 #A m j 2 2 then (mV A hFix uWin).x m j 2 2 else 0))=
  (∑ p∈v3 A m j,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)) / (2*(medD #A:ℚ)))
 {tid:ℕ} (ht_lo:27≤ tid) (ht_hi:tid≤31) (a1 a2:ℤ)
 (hvr:vy (mV A hFix uWin).n (mV A hFix uWin).hFix (mV A hFix uWin).uWin (tid,a1,a2,0)=true) :
 let V:=mV A hFix uWin
 if v4 tid then v2 V tid a1 a2=0 else v2 V tid a1 a2≤0:=by
 intro V
 set n:=#A
 set d:=medD n
 have b:0< d:=by
  have c:2≤ n*(n - 1):=calc 2≤6*1:=by decide
   _≤ n*(n - 1):=Nat.mul_le_mul hlo (by omega)
  exact Nat.div_pos c (by decide)
 have e:(0:ℚ)<(d:ℚ):=by exact_mod_cast b
 have g:0< M:=NeZero.pos M;have hVp':∀ m j:ℤ,1≤ j→ V.p m j=(#(oP A m j):ℚ) / (d:ℚ):=hVp_ori;have k:=@vY;simp only[vy,qba,dq,beq_iff_eq] at hvr;rcases hvr with ⟨⟨_,hdom⟩,_⟩;have l:V.n=n:=rfl
 have o:tid=27∨tid=28∨tid=29∨tid=30∨tid=31:=by omega
 rcases o with rfl | rfl | rfl | rfl | rfl
 ·
  have q:1≤ a1:=(by simpa[qba,dq] using hdom:1≤ a1∧a1≤5).1
  rw[if_neg (by decide:¬ v4 27=true)];dsimp only[v2];simp only[l,vI];rw[vt,za0,hVp_ori (-1) a1 q];have s:∀ L:List ℕ,(L.map fun r=>if v5 n (-1) a1 0 r then V.x (-1) a1 0 r else 0).sum=
   (∑ p∈oP A (-1) a1,(L.map fun r=>if v5 n (-1) a1 0 r then v6 A p 0 r else 0).sum) / (d:ℚ):=fun L=>by
   induction L with | nil=>simp | cons r tl ih=>
    simp only[qmc,qsc,ih,sad];by_cases hv:v5 n (-1) a1 0 r=true
    · simp only[hv,itt];rw[hVx_ori (-1) a1 q 0 r];ring
    · simp[hv]
  rw[s];have u: ∑ p∈oP A (-1) a1,((List.range (n / 2+1)).map fun r=>if v5 n (-1) a1 0 r then v6 A p 0 r else 0).sum≤
   (if a1== 1 then (9 / 64:ℚ) else 1 / (2:ℚ)^(a1.toNat+2))*#(oP A (-1) a1):=by
   calc _≤ ∑ _p∈oP A (-1) a1,(if a1== 1 then (9 / 64:ℚ) else 1 / (2:ℚ)^(a1.toNat+2)):=sum_le_sum fun p hp=>by
         have ⟨hodd,hm,hpj,hj⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have v:=(vL q hp).1
         have w:=(vP g hA hinj hbA haA hba hm (by omega:1≤ a1.toNat) v).2.1
         have y:((List.range (n / 2+1)).map fun r=>if v5 n (-1) a1 0 r then v6 A p 0 r else 0).sum≤
             ∑ row∈(hX A p.1 p.2).filter (fun row=>eT p.1 p.2 row=0),(1:ℚ) / (4:ℚ)^#row.1:=by
           have h1:∀ r∈List.range (n / 2+1),
               (if v5 n (-1) a1 0 r then v6 A p 0 r else 0)≤
               ∑ row∈((hX A p.1 p.2).filter (fun row=>eT p.1 p.2 row=0)).filter (fun row=>#row.1=r),(1:ℚ) / (4:ℚ)^#row.1:=fun r _ => by
             split_ifs
             · unfold v6;refine le_of_eq (sum_congr (by ext row;simp only[mf];exact ⟨fun ⟨h1,h2,h3⟩=>⟨⟨h1,h3⟩,h2⟩,fun ⟨⟨h1,h3⟩,h2⟩=>⟨h1,h2,h3⟩⟩) fun row hrow=>by rw[(mf.mp hrow).2])
             · exact sum_nonneg fun _ _ => by positivity
           have z:((List.range (n / 2+1)).map fun r=>if v5 n (-1) a1 0 r then v6 A p 0 r else 0).sum≤
               ((List.range (n / 2+1)).map fun r=> ∑ row∈((hX A p.1 p.2).filter (fun row=>eT p.1 p.2 row=0)).filter (fun row=>#row.1=r),(1:ℚ) / (4:ℚ)^#row.1).sum:=
             k _ _ _ h1
           refine z.trans ?_;rw[← List.sum_toFinset _ List.nodup_range,← sum_biUnion]
           · exact sum_le_sum_of_subset_of_nonneg (fun row hr=>by rcases mem_biUnion.mp hr with ⟨_,_,hh⟩;exact (mf.mp hh).1) fun _ _ _ => div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
           · intro r1 _ r2 _ hne';exact dl.mpr fun row h1' h2' =>hne' ((mf.mp h1').2.symm.trans (mf.mp h2').2)
         have ha:(if a1.toNat=1 then (9 / 64:ℚ) else 1 / (2:ℚ)^(a1.toNat+2))=
             (if a1== 1 then (9 / 64:ℚ) else 1 / (2:ℚ)^(a1.toNat+2)):=by
           by_cases h1:a1=1 <;> simp[h1] <;> omega
         rw[ha] at w;exact y.trans w
     _ = _:=by rw[sct,nsmul_eq_mul];ring
  have hb:=div_le_div_of_nonneg_right u e.le;rw[mul_div_assoc] at hb;linarith
 ·
  have q:1≤ a1:=(by simpa[qba,dq] using hdom:1≤ a1∧a1≤5).1
  rw[if_neg (by decide:¬ v4 28=true)];dsimp only[v2];simp only[l];rw[vt,za0,hVp_ori (-1) a1 q];have s:∀ L:List ℕ,
   (L.map fun r=>if v5 n (-1) a1 0 r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - a1) r:ℚ)*V.x (-1) a1 0 r else 0).sum=
   (∑ p∈oP A (-1) a1,(L.map fun r=>if v5 n (-1) a1 0 r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - a1) r:ℚ)*v6 A p 0 r else 0).sum) / (d:ℚ):=fun L=>by
   induction L with | nil=>simp | cons r tl ih=>
    simp only[qmc,qsc,ih,sad];by_cases hv:v5 n (-1) a1 0 r=true
    · simp only[hv,itt];rw[hVx_ori (-1) a1 q 0 r,mul_div_assoc',mul_sum];ring
    · simp[hv]
  rw[s];have u: ∑ p∈oP A (-1) a1,((List.range (n / 2+1)).map fun r=>
   if v5 n (-1) a1 0 r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - a1) r:ℚ)*v6 A p 0 r else 0).sum≤#(oP A (-1) a1):=by
   calc _≤ ∑ _p∈oP A (-1) a1,(1:ℚ):=sum_le_sum fun p hp=>by
         have ⟨hodd,hm,hpj,_⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have v:=(vL q hp).1
         have w:=(vP g hA hinj hbA haA hba hm (by omega:1≤ a1.toNat) v).1
         have h1:∀ r∈List.range (n / 2+1),
             (if v5 n (-1) a1 0 r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - a1) r:ℚ)*v6 A p 0 r else 0)≤
             ∑ row∈((hX A p.1 p.2).filter (fun row=>eT p.1 p.2 row=0)).filter (fun row=>#row.1=r),
               (1:ℚ) / (Nat.choose (2*#row.1 - a1.toNat) #row.1:ℚ):=fun r _ => by
           by_cases hv:v5 n (-1) a1 0 r=true
           · simp only[hv,itt];unfold v6;rw[mul_sum]
             refine le_of_eq (sum_congr (by ext row;simp only[mf];exact ⟨fun ⟨h1,h2,h3⟩=>⟨⟨h1,h3⟩,h2⟩,fun ⟨⟨h1,h3⟩,h2⟩=>⟨h1,h2,h3⟩⟩) fun row hrow=>?_);have hc:=(mf.mp hrow).2;rw[hc]
             have hno_bad:r≥ a1.toNat:=by simp[v5,qba] at hv;omega
             have hd:2*(r:ℤ) - a1=((2*r - a1.toNat:ℕ):ℤ):=by omega
             rw[hd];unfold iComb
             simp only[show ¬(((2*r - a1.toNat:ℕ):ℤ)<0) by omega,
               show ¬((r:ℤ)<0) by omega,show ¬((r:ℤ)>((2*r - a1.toNat:ℕ):ℤ)) by omega,
               Bool.or_self,bft,itf,decide_false,Int.toNat_natCast]
             have hp4:((2^(2*r):ℕ):ℚ)=(4:ℚ)^r:=by rw[show (4:ℚ)=2^2 by norm_num,← pow_mul];norm_cast
             rw[hp4];field_simp[pow_ne_zero r (by norm_num:(4:ℚ)≠0)]
           · simp only[hv,itf];exact sum_nonneg fun _ _ => div_nonneg (by norm_num) (Nat.cast_nonneg _)
         have z:((List.range (n / 2+1)).map fun r=>if v5 n (-1) a1 0 r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - a1) r:ℚ)*v6 A p 0 r else 0).sum≤
             ((List.range (n / 2+1)).map fun r=> ∑ row∈((hX A p.1 p.2).filter (fun row=>eT p.1 p.2 row=0)).filter (fun row=>#row.1=r),
               (1:ℚ) / (Nat.choose (2*#row.1 - a1.toNat) #row.1:ℚ)).sum:=
           k _ _ _ h1
         refine z.trans ?_;rw[← List.sum_toFinset _ List.nodup_range,← sum_biUnion]
         · exact (sum_le_sum_of_subset_of_nonneg (fun row hr=>by rcases mem_biUnion.mp hr with ⟨_,_,hh⟩;exact (mf.mp hh).1) fun _ _ _ => div_nonneg (by norm_num) (Nat.cast_nonneg _)).trans w
         · intro r1 _ r2 _ hne';exact dl.mpr fun row h1' h2' =>hne' ((mf.mp h1').2.symm.trans (mf.mp h2').2)
     _ = _:=by simp
  exact sub_nonpos.mpr (div_le_div_of_nonneg_right u e.le)
 ·
  have hj2:2≤ a1:=(by simpa[qba,dq] using hdom:2≤ a1∧a1≤5).1
  rw[if_neg (by decide:¬ v4 29=true)];dsimp only[v2];simp only[l,vI]
  rw[hsumF_eq_ori (-1) a1 (oL rfl) (by omega),hVp_ori (-1) a1 (by omega)]
  have hlj:(if a1== 1 then (9 / 64:ℚ) else 1 / (2:ℚ)^(a1.toNat+2))=1 / (2:ℚ)^(a1.toNat+2):=by
   simp[show a1≠1 by omega]
  rw[hlj];have u: ∑ p∈oP A (-1) a1,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1≤
   (9 / 64+1 / (2:ℚ)^(a1.toNat+2))*#(oP A (-1) a1):=by
   calc _≤ ∑ _p∈oP A (-1) a1,(9 / 64+1 / (2:ℚ)^(a1.toNat+2)):=sum_le_sum fun p hp=>by
         have ⟨hodd,hm,_,_⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd
         have v:=(vL (by omega) hp).1
         have hi:=(vP g hA hinj hbA haA hba hm (by omega:1≤ a1.toNat) v).2.2.1
         have hj:=wp g hA hinj hbA haA hba (by omega:2≤ a1.toNat) v
         rw[← sum_filter_add_sum_filter_not (hX A p.1 p.2) (fun row=>p.2∈row.2)];linarith
     _ = _:=by rw[sct,nsmul_eq_mul];ring
  have hb:=div_le_div_of_nonneg_right u e.le;rw[mul_div_assoc] at hb;linarith
 ·
  have hj3:3≤ a1:=(by simpa[qba,dq] using hdom:3≤ a1∧a1≤5).1
  rw[if_neg (by decide:¬ v4 30=true)];dsimp only[v2];simp only[l]
  rw[hVp_ori (-1) a1 (by omega)];have hk:(16:ℚ)*((if v5 n (-1) a1 0 2 then V.x (-1) a1 0 2 else 0)+
   (if v5 n (-1) a1 1 2 then V.x (-1) a1 1 2 else 0)+
   (if v5 n (-1) a1 2 2 then V.x (-1) a1 2 2 else 0))≤2*(#(oP A (-1) a1):ℚ) / (d:ℚ):=by
   have ht:∀ t:ℕ,(if v5 n (-1) a1 t 2 then V.x (-1) a1 t 2 else 0)=
    (∑ p∈oP A (-1) a1,if v5 n (-1) a1 t 2 then v6 A p t 2 else 0) / (d:ℚ):=fun t=>by
    by_cases hv:v5 n (-1) a1 t 2=true
    · simp only[hv,itt];exact hVx_ori (-1) a1 (by omega) t 2
    · simp[hv]
   rw[ht 0,ht 1,ht 2];simp_rw[← add_div,← sad,mul_div_assoc',mul_sum];refine div_le_div_of_nonneg_right ?_ e.le
   calc _≤ ∑ _p∈oP A (-1) a1,(2:ℚ):=sum_le_sum fun p hp=>by
         have ⟨hodd,hm,_,_⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd
         have v:=(vL (by omega) hp).1
         have hE7:=(vP g hA hinj hbA haA hba hm (by omega:1≤ a1.toNat) v).2.2.2
         have hv0:v5 n (-1) a1 0 2=false:=by simp[v5];omega
         simp only[hv0,bft,itf,za0];have hq:∀ t:ℕ,(1≤ t)→(16:ℚ)*(if v5 n (-1) a1 t 2 then v6 A p t 2 else 0)≤
             (#(((hX A p.1 p.2).filter (fun row=>p.2∈row.2)).filter fun row=>#row.1=2∧eT p.1 p.2 row=t):ℚ):=fun t ht1=>by
           split_ifs
           · unfold v6;rw[sct,nsmul_eq_mul]
             rw[show (16:ℚ)*((_:ℚ)*(1 / 4^2))=(_:ℚ) by ring]
             norm_cast;refine clc fun row hrow=>?_
             have ⟨hhi',hr2,htt⟩:=mf.mp hrow
             have haQ:p.2∈row.2:=by
               by_contra ha_nQ
               have hu:=(vm hA hbA haA hba (fsu _ _ hhi')).1.resolve_left ha_nQ;have hw:=(mf.mp (mf.mp hhi').1).2.2.2.1;have:=clc hu;omega
             exact mf.mpr ⟨mf.mpr ⟨hhi',haQ⟩,hr2,htt⟩
           · norm_num
         have hx:Disjoint (((hX A p.1 p.2).filter (fun row=>p.2∈row.2)).filter fun row=>#row.1=2∧eT p.1 p.2 row=1)
             (((hX A p.1 p.2).filter (fun row=>p.2∈row.2)).filter fun row=>#row.1=2∧eT p.1 p.2 row=2):=
           dl.mpr fun row h1 h2=>by have:=(mf.mp h1).2.2;have:=(mf.mp h2).2.2;omega
         have hy:#(((hX A p.1 p.2).filter (fun row=>p.2∈row.2)).filter fun row=>#row.1=2∧eT p.1 p.2 row=1)+
             #(((hX A p.1 p.2).filter (fun row=>p.2∈row.2)).filter fun row=>#row.1=2∧eT p.1 p.2 row=2)≤
             #(((hX A p.1 p.2).filter (fun row=>p.2∈row.2)).filter fun row=>#row.1=2):=by
           rw[← cud hx]
           exact clc fun row hr=>by rcases mu.mp hr with h | h <;> exact mf.mpr ⟨(mf.mp h).1,(mf.mp h).2.1⟩
         have hz:((#(((hX A p.1 p.2).filter (fun row=>p.2∈row.2)).filter fun row=>#row.1=2∧eT p.1 p.2 row=1)+#(((hX A p.1 p.2).filter (fun row=>p.2∈row.2)).filter fun row=>#row.1=2∧eT p.1 p.2 row=2):ℕ):ℚ)≤(#(((hX A p.1 p.2).filter (fun row=>p.2∈row.2)).filter fun row=>#row.1=2):ℚ):=Nat.cast_le.mpr hy;rw[nca] at hz
         rw[mul_add];linarith [hq 1 (by omega),hq 2 (by omega),show ((#(((hX A p.1 p.2).filter (fun row=>p.2∈row.2)).filter fun row=>#row.1=2):ℕ):ℚ)≤2 by exact_mod_cast hE7,hz]
     _ = _:=by rw[sct,nsmul_eq_mul];ring
  rw[mul_div_assoc] at hk;linarith
 ·
  have hj2:2≤ a1:=(by simpa[qba,dq] using hdom:2≤ a1∧a1≤5).1
  rw[if_neg (by decide:¬ v4 31=true)];dsimp only[v2];simp only[l];have haa:∀ (ts:List Nat) (init:ℚ),
   ts.foldl (fun acc t=>(List.range (n / 2+1)).foldl (fun a r=>
    if v5 n (-1) a1 t r && (t== 2 || r< a1.toNat) then a+V.x (-1) a1 t r else a) acc) init=
   init+(ts.map fun t=>((List.range (n / 2+1)).map fun r=>
    if v5 n (-1) a1 t r && (t== 2 || r< a1.toNat) then V.x (-1) a1 t r else 0).sum).sum:=by
   intro ts;induction ts with
   | nil=>intro init;simp
   | cons t tl ih=>intro init;simp only[List.foldl_cons,qmc,qsc];rw[vt,ih];ring
  rw[haa,za0,hVp_ori (-1) a1 (by omega)];have hab:∀ (ts:List Nat),
   (ts.map fun t=>((List.range (n / 2+1)).map fun r=>
    if v5 n (-1) a1 t r && (t== 2 || r< a1.toNat) then V.x (-1) a1 t r else 0).sum).sum=
   (∑ p∈oP A (-1) a1,(ts.map fun t=>((List.range (n / 2+1)).map fun r=>
    if v5 n (-1) a1 t r && (t== 2 || r< a1.toNat) then v6 A p t r else 0).sum).sum) / (d:ℚ):=by
   intro ts;induction ts with
   | nil=>simp
   | cons t tl ih=>
    simp only[qmc,qsc,ih,sad,add_div];congr 1;induction (List.range (n / 2+1)) with
    | nil=>simp
    | cons r rtl ihr=>
     simp only[qmc,qsc,ihr,sad,add_div];congr 1;by_cases hv':(v5 n (-1) a1 t r && (t== 2 || r< a1.toNat))=true
     · simp only[hv',itt];exact hVx_ori (-1) a1 (by omega) t r
     · simp only[hv',bft,itf,sum_const_zero,zero_div]
  rw[hab];have u: ∑ p∈oP A (-1) a1,(([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
   if v5 n (-1) a1 t r && (t== 2 || r< a1.toNat) then v6 A p t r else 0).sum).sum≤(9 / 64:ℚ)*#(oP A (-1) a1):=by
   calc _≤ ∑ _p∈oP A (-1) a1,(9 / 64:ℚ):=sum_le_sum fun p hp=>by
         have ⟨hodd,hm,_,_⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd
         have v:=(vL (by omega) hp).1
         have hi:=(vP g hA hinj hbA haA hba hm (by omega:1≤ a1.toNat) v).2.2.1
         let Fend:=(hX A p.1 p.2).filter fun row=>p.2∈row.2
         have hto:(([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
               if v5 n (-1) a1 t r && (t== 2 || r< a1.toNat) then v6 A p t r else 0).sum).sum≤
             ∑ row∈Fend,(1:ℚ) / (4:ℚ)^#row.1:=by
           have had:∀ t r:ℕ,
               (if v5 n (-1) a1 t r && (t== 2 || r< a1.toNat) then v6 A p t r else 0)≤
               ∑ row∈Fend.filter (fun row=>#row.1=r∧eT p.1 p.2 row=t),(1:ℚ) / (4:ℚ)^#row.1:=fun t r=>by
             split_ifs with hv
             · unfold v6;have hae:(hX A p.1 p.2).filter (fun row=>#row.1=r∧eT p.1 p.2 row=t)⊆
                   Fend.filter (fun row=>#row.1=r∧eT p.1 p.2 row=t):=fun row hrow=>by
                 have ⟨hhi',hc,o⟩:=mf.mp hrow;refine mf.mpr ⟨mf.mpr ⟨hhi',?_⟩,hc,o⟩;simp only[qba,qbot,beq_iff_eq,dq] at hv;rcases hv.2 with rfl | hw
                 · unfold eT at o;split_ifs at o <;> first | omega | assumption
                 · by_contra ha_nQ;have hu:=(vm hA hbA haA hba (fsu _ _ hhi')).1.resolve_left ha_nQ;have hw:=(mf.mp (mf.mp hhi').1).2.2.2.1;have:=clc hu;omega
               calc _ = ∑ row∈(hX A p.1 p.2).filter (fun row=>#row.1=r∧eT p.1 p.2 row=t),(1:ℚ) / (4:ℚ)^#row.1:=
                     sum_congr rfl fun row hrow=>by rw[(mf.mp hrow).2.1]
                 _≤ _:=sum_le_sum_of_subset_of_nonneg hae fun _ _ _ => by positivity
             · exact sum_nonneg fun _ _ => by positivity
           have haf:(([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
                 if v5 n (-1) a1 t r && (t== 2 || r< a1.toNat) then v6 A p t r else 0).sum).sum≤
               ∑ x∈(({0,1,2}:Finset ℕ)×ˢ Finset.range (n / 2+1)),
                 ∑ row∈Fend.filter (fun row=>#row.1=x.2∧eT p.1 p.2 row=x.1),(1:ℚ) / (4:ℚ)^#row.1:=by
             rw[sum_product]
             have hl:∀ f':ℕ→ℚ,∑ r∈Finset.range (n / 2+1),f' r=((List.range (n / 2+1)).map f').sum:=fun f' =>by
               rw[← List.sum_toFinset _ List.nodup_range];congr 1;ext r;simp
             simp only[sum_insert (by decide:(0:ℕ)∉({1,2}:Finset ℕ)),sum_insert (by decide:(1:ℕ)∉({2}:Finset ℕ)),ssn,qmc,List.map_nil,qsc,List.sum_nil,add_zero,hl];have hli:∀ t:ℕ,((List.range (n / 2+1)).map fun r=>if v5 n (-1) a1 t r && (t== 2 || r< a1.toNat) then v6 A p t r else 0).sum≤
                 ((List.range (n / 2+1)).map fun r=> ∑ row∈Fend.filter (fun row=>#row.1=r∧eT p.1 p.2 row=t),(1:ℚ) / (4:ℚ)^#row.1).sum:=fun t=>by
               induction (List.range (n / 2+1)) with | nil=>simp | cons r tl ih=>
                 simp only[qmc,qsc];exact add_le_add (had t r) ih
             linarith [hli 0,hli 1,hli 2]
           refine haf.trans ?_;rw[← sum_biUnion]
           · exact sum_le_sum_of_subset_of_nonneg (fun row hr=>by rcases mem_biUnion.mp hr with ⟨_,_,hh⟩;exact (mf.mp hh).1) fun _ _ _ => div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
           · intro x1 _ x2 _ hj;exact dl.mpr fun row h1 h2=>hj (Prod.ext
               ((mf.mp h1).2.2.symm.trans (mf.mp h2).2.2)
               ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1))
         exact hto.trans hi
     _ = _:=by rw[sct,nsmul_eq_mul];ring
  have hb:=div_le_div_of_nonneg_right u e.le;rw[mul_div_assoc] at hb;linarith
set_option maxHeartbeats 1200000 in
lemma wu {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 (hlo:6≤#A) (hhi:#A≤99) (hFix uWin:ℕ)
 (hT_B2:tS A≤#(oP A 1 2))
 (hB4_V4:#(oP A 1 4)≤#(oP A (-1) 4))
 (h2T_V4:2*tS A≤3*(#(oP A (-1) 4) - #(oP A 1 4)))
 (hE9_prop:∀ j:ℕ,2≤ j→ j≤4→
  ∑ p∈oP A (-1) j,∑ r∈(hX A p.1 p.2).filter (fun r=>eT p.1 p.2 r=0),
   (1:ℚ) / (4:ℚ)^#r.1≤
  (1 / (2:ℚ)^(j+2))*((#(oP A (-1) j):ℚ) - (#(oP A 1 j):ℚ)+
   if j=2 then (tS A:ℚ) else 0))
 (hVp_ori:∀ m j:ℤ,1≤ j→(mV A hFix uWin).p m j=(#(oP A m j):ℚ) / (medD #A:ℚ))
 (hVx_ori:∀ m j:ℤ,1≤ j→∀ t r:ℕ,
  (mV A hFix uWin).x m j t r=(∑ p∈oP A m j,v6 A p t r) / (medD #A:ℚ))
 (hsumF_eq_ori:∀ m j:ℤ,(m=-1∨m=0)→1≤ j→
  [0,1,2].foldl (fun acc t=>
   (List.range (#A / 2+1)).foldl (fun a r=>
    if v5 #A m j t r then a+(mV A hFix uWin).x m j t r else a) acc) 0=
  (∑ p∈oP A m j,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1) / (medD #A:ℚ))
 (hsumM2_eq:∀ m j:ℤ,(m=-1∨m=0)→
  (16:ℚ)*((if v5 #A m j 0 2 then (mV A hFix uWin).x m j 0 2 else 0)+
   (if v5 #A m j 1 2 then (mV A hFix uWin).x m j 1 2 else 0)+
   (if v5 #A m j 2 2 then (mV A hFix uWin).x m j 2 2 else 0))=
  (∑ p∈v3 A m j,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)) / (2*(medD #A:ℚ)))
 {tid:ℕ} (ht_lo:32≤ tid) (ht_hi:tid≤35) (a1 a2:ℤ)
 (hvr:vy (mV A hFix uWin).n (mV A hFix uWin).hFix (mV A hFix uWin).uWin (tid,a1,a2,0)=true) :
 let V:=mV A hFix uWin
 if v4 tid then v2 V tid a1 a2=0 else v2 V tid a1 a2≤0:=by
 intro V
 set n:=#A
 set d:=medD n
 have c:0< d:=by
  have e:2≤ n*(n - 1):=calc 2≤6*1:=by decide
   _≤ n*(n - 1):=Nat.mul_le_mul hlo (by omega)
  exact Nat.div_pos e (by decide)
 have f:(0:ℚ)<(d:ℚ):=by exact_mod_cast c
 have g:0< M:=NeZero.pos M;have k:∀ m j:ℤ,1≤ j→ V.p m j=(#(oP A m j):ℚ) / (d:ℚ):=hVp_ori;have l:=@vY;simp only[vy,qba,dq,beq_iff_eq] at hvr;rcases hvr with ⟨⟨_,hdom⟩,_⟩;have o:V.n=n:=rfl
 have q:tid=32∨tid=33∨tid=34∨tid=35:=by omega
 rcases q with rfl | rfl | rfl | rfl
 ·
  rw[if_neg (by decide:¬ v4 32=true)];dsimp only[v2];simp only[o]
  rw[hsumM2_eq 0 1 (oR rfl),hVp_ori 0 1 (by omega),hVp_ori 1 1 (by omega)];have s:=wC hA hinj;have u: ∑ p∈oP A 0 1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)≤
   #((oP A 0 1).filter fun p=>∃ r∈hX A p.1 p.2,#r.1=2):=by
   calc _≤ ∑ p∈oP A 0 1,(if ∃ r∈hX A p.1 p.2,#r.1=2 then (1:ℚ) else 0):=sum_le_sum fun p hp=>by
         by_cases he:∃ r∈hX A p.1 p.2,#r.1=2
         · rw[if_pos he];have ⟨hodd,hm0,hj1,_⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;exact_mod_cast (vR g hA hinj hbA haA hba hm0 (oR hj1)).1
         · rw[if_neg he];push_neg at he;rw[filter_eq_empty_iff.mpr (fun r hr h2=>he r hr h2),card_empty];norm_num
     _ = _:=by simp[sbl]
  have hE8q:(2:ℚ)*#((oP A 0 1).filter fun p=>∃ r∈hX A p.1 p.2,#r.1=2)≤
   #(oP A 0 1)+#(oP A 1 1)+2:=by exact_mod_cast s
  change (∑ p∈v3 A 0 1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)) / (2*(d:ℚ))*2 -
   (#(oP A 0 1):ℚ) / d - (#(oP A 1 1):ℚ) / d - 2 / d≤0
  have h2: ∑ p∈v3 A 0 1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)=
   2* ∑ p∈oP A 0 1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ):=by
   let S1:=oP A 0 1
   let S2:=(v3 A 0 1).filter fun p=>¬ (oA A p.1 p.2).Nonempty
   have v:S1=(v3 A 0 1).filter fun p=>(oA A p.1 p.2).Nonempty:=by ext p;simp[S1,oP,v3,and_assoc]
   rw[← sum_filter_add_sum_filter_not (v3 A 0 1) (fun p=>(oA A p.1 p.2).Nonempty),← v];have hbij: ∑ p∈S2,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)=
    ∑ p∈S1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ):=
    sum_bij (fun p _ => p.swap)
     (fun ⟨b,a⟩ hp=>by
      have ⟨hpMJ,y⟩:=mf.mp hp;have ⟨hodd,hm',hpj⟩:=mf.mp hpMJ;have ⟨hbA,haA,hba⟩:=mo.mp hodd
      have w:(oA A a b).Nonempty:=by
       by_contra hno;unfold pJ at hpj;simp[nne2.mp y,nne2.mp hno] at hpj
      exact mf.mpr ⟨mo.mpr ⟨haA,hbA,hba.symm⟩,by dsimp only[Prod.swap];rw[vx hA hinj hbA haA hba];exact hm',by dsimp only[Prod.swap];rw[vz];exact hpj,w⟩)
     (fun _ _ _ _ h=>Prod.swap_injective h)
     (fun ⟨a,b⟩ hp=>by
      have ⟨hodd,hm',hpj,w⟩:=mf.mp hp;have ⟨haA,hbA,hab⟩:=mo.mp hodd
      have y:¬ (oA A b a).Nonempty:=fun h1=>by unfold pJ at hpj;rw[if_pos ⟨w,h1⟩] at hpj;omega
      exact ⟨(b,a),mf.mpr ⟨mf.mpr ⟨mo.mpr ⟨hbA,haA,hab.symm⟩,by rw[vx hA hinj haA hbA hab];exact hm',by rw[vz];exact hpj⟩,y⟩,rfl⟩)
     (fun p _ => by
      norm_cast;refine card_bij (fun row _ => row.swap)
       (fun row hr=>by have ⟨hh,hc⟩:=mf.mp hr;have hl:=(mf.mp (mf.mp hh).1).2.2.2.1;exact mf.mpr ⟨vK.mp hh,by dsimp[Prod.swap];rw[← hl];exact hc⟩)
       (fun _ _ _ _ h=>Prod.swap_injective h)
       (fun row hr=>by have ⟨hh,hc⟩:=mf.mp hr;have hl:=(mf.mp (mf.mp hh).1).2.2.2.1;exact ⟨row.swap,mf.mpr ⟨vK.mp hh,by dsimp[Prod.swap];rw[← hl];exact hc⟩,rfl⟩))
   linarith
  rw[h2];have z:(2* ∑ p∈oP A 0 1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)) / (2*(d:ℚ))*2 - (#(oP A 0 1):ℚ) / d - (#(oP A 1 1):ℚ) / d - 2 / d=
   (2* ∑ p∈oP A 0 1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ) - #(oP A 0 1) - #(oP A 1 1) - 2) / d:=by ring
  rw[z];exact div_nonpos_of_nonpos_of_nonneg (by linarith) f.le
 ·
  rw[if_neg (by decide:¬ v4 33=true)];dsimp only[v2];simp only[o];rw[k 1 2 (by omega)];have hVT:V.T=(tS A:ℚ) / (d:ℚ):=rfl;rw[hVT,sub_nonpos]
  have hb:(tS A:ℚ)≤(#(oP A 1 2):ℚ):=by exact_mod_cast hT_B2
  exact (div_le_div_iff_of_pos_right f).mpr (by convert hb)
 ·
  rw[if_neg (by decide:¬ v4 34=true)];dsimp only[v2];simp only[o];rw[k (-1) 4 (by omega),k 1 4 (by omega)]
  have hq:2*(tS A:ℚ)≤3*(#(oP A (-1) 4) - #(oP A 1 4)):=by
   have h:((2*tS A:ℕ):ℚ)≤((3*(#(oP A (-1) 4) - #(oP A 1 4)):ℕ):ℚ):=by exact_mod_cast h2T_V4
   push_cast[Nat.cast_sub hB4_V4] at h;exact h
  rw[show V.T=(tS A:ℚ) / (d:ℚ) by rfl]
  have:2*((tS A:ℚ) / d) - 3*((#(oP A (-1) 4):ℚ) / d)+3*((#(oP A 1 4):ℚ) / d)=
   (2*tS A - 3*(#(oP A (-1) 4) - #(oP A 1 4))) / d:=by ring
  rw[this];exact div_nonpos_of_nonpos_of_nonneg (by linarith) f.le
 ·
  have ⟨hj2,hj4⟩:2≤ a1∧a1≤4:=by simpa[qba,dq] using hdom
  rw[if_neg (by decide:¬ v4 35=true)];dsimp only[v2];simp only[o]
  rw[vt,za0,k (-1) a1 (by omega),k 1 a1 (by omega)];have hd:∀ L:List ℕ,(L.map fun r=>if v5 n (-1) a1 0 r then V.x (-1) a1 0 r else 0).sum=
   (∑ p∈oP A (-1) a1,(L.map fun r=>if v5 n (-1) a1 0 r then v6 A p 0 r else 0).sum) / (d:ℚ):=fun L=>by
   induction L with | nil=>simp | cons r tl ih=>
    simp only[qmc,qsc,ih,sad];by_cases hv:v5 n (-1) a1 0 r=true
    · simp only[hv,itt];rw[hVx_ori (-1) a1 (by omega) 0 r];ring
    · simp[hv]
  rw[hd];have u: ∑ p∈oP A (-1) a1,((List.range (n / 2+1)).map fun r=>if v5 n (-1) a1 0 r then v6 A p 0 r else 0).sum≤
   ∑ p∈oP A (-1) a1,∑ row∈(hX A p.1 p.2).filter (fun row=>eT p.1 p.2 row=0),(1:ℚ) / (4:ℚ)^#row.1:=
   sum_le_sum fun p hp=>by
    have h1:∀ r∈List.range (n / 2+1),(if v5 n (-1) a1 0 r then v6 A p 0 r else 0)≤
     ∑ row∈((hX A p.1 p.2).filter (fun row=>eT p.1 p.2 row=0)).filter (fun row=>#row.1=r),(1:ℚ) / (4:ℚ)^#row.1:=fun r _ => by
     split_ifs
     · unfold v6;refine le_of_eq (sum_congr (by ext row;simp only[mf];exact ⟨fun ⟨h1,h2,h3⟩=>⟨⟨h1,h3⟩,h2⟩,fun ⟨⟨h1,h3⟩,h2⟩=>⟨h1,h2,h3⟩⟩) fun row hrow=>by rw[(mf.mp hrow).2])
     · exact sum_nonneg fun _ _ => by positivity
    have hf:((List.range (n / 2+1)).map fun r=>if v5 n (-1) a1 0 r then v6 A p 0 r else 0).sum≤
     ((List.range (n / 2+1)).map fun r=> ∑ row∈((hX A p.1 p.2).filter (fun row=>eT p.1 p.2 row=0)).filter (fun row=>#row.1=r),(1:ℚ) / (4:ℚ)^#row.1).sum:=
     l _ _ _ h1
    refine hf.trans ?_;rw[← List.sum_toFinset _ List.nodup_range,← sum_biUnion]
    · exact sum_le_sum_of_subset_of_nonneg (fun row hr=>by rcases mem_biUnion.mp hr with ⟨_,_,hh⟩;exact (mf.mp hh).1) fun _ _ _ => div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
    · intro r1 _ r2 _ hne';exact dl.mpr fun row h1' h2' =>hne' ((mf.mp h1').2.symm.trans (mf.mp h2').2)
  have hg:=hE9_prop a1.toNat (by omega) (by omega)
  have hi:(a1.toNat:ℤ)=a1:=by omega
  rw[hi] at hg
  have hj:(if a1== 2 then (1 / 16:ℚ)*V.T else 0)=(1 / (2:ℚ)^(a1.toNat+2))*((if a1.toNat=2 then (tS A:ℚ) else 0) / (d:ℚ)):=by
   by_cases h2:a1=2
   · subst h2;change (1 / 16:ℚ)*((tS A:ℚ) / (d:ℚ))=_;rw[show (d:ℚ)=(medD #A:ℚ) from rfl,show Int.toNat 2=2 by rfl];norm_num
   · simp[h2,show a1.toNat≠2 by omega]
  rw[hj];have hk:=div_le_div_of_nonneg_right (u.trans hg) f.le;rw[mul_div_assoc,add_div,sub_div] at hk;rw[mul_add,mul_sub] at hk;linarith
set_option maxHeartbeats 800000 in
lemma wo {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 (hlo:6≤#A) (hFix uWin:ℕ)
 (hd_eq:2*medD #A=#A.offDiag)
 (hCh:hFix=#((univ:Finset (ZMod M)).filter fun c=>#(dom A c)=6)∨hFix=2)
 (hrExpr_eq:∀ t r:ℕ,t≤2→1≤ r→2*r+2 - t≤#A→
  vn (mV A hFix uWin) t r=(vb A t r:ℚ) / (2*(medD #A:ℚ)*(4:ℚ)^r))
 (hsumZ_eq:∀ (s:ℕ) (f:ℕ→ℕ→ℕ),
  (zL #A s).foldl (fun acc p=>acc+(f p.1 p.2:ℚ)*(mV A hFix uWin).Z s p.1 p.2) 0=
  (((zL #A s).map fun p=>f p.1 p.2*zCount A s p.1 p.2).sum:ℚ) / (mN #A:ℚ))
 (hi6_eq:vw (mV A hFix uWin)=(6*(#((univ:Finset (ZMod M)).filter fun c=>#(dom A c)=6):ℚ)) / (medD #A:ℚ))
 {tid:ℕ} (ht_lo:36≤ tid) (ht_hi:tid≤48) (a1 a2:ℤ)
 (hvr:vy (mV A hFix uWin).n (mV A hFix uWin).hFix (mV A hFix uWin).uWin (tid,a1,a2,0)=true) :
 let V:=mV A hFix uWin
 if v4 tid then v2 V tid a1 a2=0 else v2 V tid a1 a2≤0:=by
 intro V
 set n:=#A
 set d:=medD n
 let c6:=(univ:Finset (ZMod M)).filter fun c=>#(dom A c)=6
 have b:(0:ℚ)<(n:ℚ):=by exact_mod_cast (by omega:0< n)
 have e:0< d:=Nat.div_pos (Nat.le_trans (by decide:2≤6*5) (Nat.mul_le_mul hlo (by omega))) (by decide:0<2)
 have g:(0:ℚ)<(d:ℚ):=by exact_mod_cast e
 have j:(0:ℚ)<(mN n:ℚ):=by dsimp[mN];positivity
 simp only[vy,qba,dq,beq_iff_eq] at hvr;rcases hvr with ⟨⟨_,hdom⟩,_⟩;have l:V.n=n:=rfl
 have m:tid=36∨tid=37∨(tid=38∨tid=39∨tid=40)∨tid=41∨tid=42∨tid=43∨tid=44∨tid=45∨tid=46∨tid=47∨tid=48:=by omega
 rcases m with rfl | rfl | h3840 | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 ·
  have o:=by simpa[qba,dq] using hdom
  have u:a1.toNat≤ n:=by dsimp[vr,V,mV] at o;omega
  rw[if_neg (by decide:¬ v4 36=true)];dsimp only[v2];simp only[l];have w:=wI hA u;change (#(lK A a1.toNat):ℚ) / (mN n:ℚ)+#(lK A (n - a1.toNat)) / (mN n:ℚ) - (M:ℚ) / (mN n:ℚ)+(Nat.choose n a1.toNat:ℚ) / (mN n:ℚ)≤0
  have hq:(#(lK A a1.toNat):ℚ)+#(lK A (n - a1.toNat))+Nat.choose n a1.toNat≤ M:=by exact_mod_cast w
  have:(#(lK A a1.toNat):ℚ) / (mN n:ℚ)+#(lK A (n - a1.toNat)) / (mN n:ℚ) - (M:ℚ) / (mN n:ℚ)+(Nat.choose n a1.toNat:ℚ) / (mN n:ℚ)=
   ((#(lK A a1.toNat):ℚ)+#(lK A (n - a1.toNat))+Nat.choose n a1.toNat - M) / (mN n:ℚ):=by ring
  rw[this];exact div_nonpos_of_nonpos_of_nonneg (by linarith) j.le
 ·
  rw[if_neg (by decide:¬ v4 37=true)];dsimp only[v2];simp only[l];have h:=hsumZ_eq a1.toNat (fun _ _ => 1);simp only[Nat.cast_one] at h
  rw[h];simp only[one_mul];exact sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast wE A a1.toNat) j.le)
 ·
  have z:2≤ a1.toNat∧a1.toNat≤ vr n:=by
   rcases h3840 with rfl | rfl | rfl <;> (change (decide (vq n uWin≤ a1.toNat) && decide (a1.toNat≤ vr n))=true at hdom;rw[qba,dq,dq] at hdom;dsimp only[vq,vr] at hdom ⊢;exact ⟨by omega,by omega⟩)
  have ha:2≤ a1.toNat:=z.1
  have hb:a1.toNat≤ n:=by dsimp[vr] at z;omega
  have he:∀ idx:ℕ,idx≤2→
   (zL n a1.toNat).foldl (fun acc p=>acc+
    ((if idx=0 then p.1*(p.1 - 1) / 2 else if idx=1 then p.1*p.2 else p.2*(p.2 - 1) / 2:ℕ):ℚ)*V.Z a1.toNat p.1 p.2) 0 -
   ([0,1,2].foldl (fun acc t=>(List.range (n / 2+1)).foldl (fun a r=>
    if 1≤ r && 2*r+2 - t≤ n then a+((vu n t r idx a1.toNat:ℚ) / (mN n:ℚ))*vn V t r else a) acc) 0)=0:=by
   intro idx hidx;have hL2:=wn hA hinj ha hb idx hidx;have hi:(zL n a1.toNat).foldl (fun acc p=>acc+
    ((if idx=0 then p.1*(p.1 - 1) / 2 else if idx=1 then p.1*p.2 else p.2*(p.2 - 1) / 2:ℕ):ℚ)*V.Z a1.toNat p.1 p.2) 0=
    (((zL n a1.toNat).map fun p=>(if idx=0 then p.1*(p.1 - 1) / 2 else if idx=1 then p.1*p.2 else p.2*(p.2 - 1) / 2)*zCount A a1.toNat p.1 p.2).sum:ℚ) / (mN n:ℚ):=
    hsumZ_eq a1.toNat (fun x y=>if idx=0 then x*(x - 1) / 2 else if idx=1 then x*y else y*(y - 1) / 2)
   have hj:([0,1,2].foldl (fun acc t=>(List.range (n / 2+1)).foldl (fun a r=>
    if 1≤ r && 2*r+2 - t≤ n then a+((vu n t r idx a1.toNat:ℚ) / (mN n:ℚ))*vn V t r else a) acc) 0)=
    ((([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
     if 1≤ r∧2*r+2 - t≤ n then
      vb A t r*iComb (2 - (t:ℤ)) ((idx:ℤ) - (t:ℤ))*
      iComb ((n:ℤ) - 2 - 2*(r:ℤ)+(t:ℤ)) ((a1.toNat - 2:ℤ) - (r:ℤ) - (idx:ℤ)+(t:ℤ))
     else 0).sum).sum:ℚ) / (2*(mN n:ℚ)):=by
    have hf:∀ (ts:List Nat) (init:ℚ),
     ts.foldl (fun acc t=>(List.range (n / 2+1)).foldl (fun a r=>
      if 1≤ r && 2*r+2 - t≤ n then a+((vu n t r idx a1.toNat:ℚ) / (mN n:ℚ))*vn V t r else a) acc) init=
     init+(ts.map fun t=>((List.range (n / 2+1)).map fun r=>
      if 1≤ r && 2*r+2 - t≤ n then ((vu n t r idx a1.toNat:ℚ) / (mN n:ℚ))*vn V t r else 0).sum).sum:=by
     intro ts;induction ts with | nil=>intro init;simp | cons t tl ih=>intro init;simp only[List.foldl_cons,qmc,qsc];rw[vt,ih];ring
    rw[hf,za0];have hk:∀ t∈([0,1,2]:List Nat),
     ((List.range (n / 2+1)).map fun r=>if 1≤ r && 2*r+2 - t≤ n then ((vu n t r idx a1.toNat:ℚ) / (mN n:ℚ))*vn V t r else 0).sum=
     (((List.range (n / 2+1)).map fun r=>if 1≤ r∧2*r+2 - t≤ n then
      vb A t r*iComb (2 - (t:ℤ)) ((idx:ℤ) - (t:ℤ))*
      iComb ((n:ℤ) - 2 - 2*(r:ℤ)+(t:ℤ)) ((a1.toNat - 2:ℤ) - (r:ℤ) - (idx:ℤ)+(t:ℤ)) else 0).sum:ℚ) / (2*(mN n:ℚ)):=fun t ht=>by
     have ht2:t≤2:=by simp at ht;omega
     induction (List.range (n / 2+1)) with
     | nil=>simp
     | cons r rtl ihr=>
      simp only[qba,dq] at ihr;simp only[qmc,qsc,qba,dq,nca];rw[ihr];by_cases hc:1≤ r∧2*r+2 - t≤ n
      · rw[if_pos hc,if_pos hc,hrExpr_eq t r ht2 hc.1 hc.2];unfold vu
        have hn:(2:ℚ)^(2*r)=(4:ℚ)^r:=by rw[show (4:ℚ)=2^2 by norm_num,← pow_mul]
        rw[show (medD n:ℚ)=(d:ℚ) from rfl,add_div];push_cast;rw[hn]
        congr 1;field_simp[g.ne',j.ne',pow_ne_zero r (by norm_num:(4:ℚ)≠0)]
        rw[show ((a1.toNat - 2:ℕ):ℤ) - ↑r - ↑idx+↑t=↑a1.toNat - 2 - ↑r - ↑idx+↑t by omega,show (medD n:ℚ)=(d:ℚ) from rfl];ring
      · rw[if_neg hc,if_neg hc,za0,Nat.cast_zero,za0]
    have ho:∀ (L:List Nat),(∀ t∈L,t∈([0,1,2]:List Nat))→
     (L.map fun t=>((List.range (n / 2+1)).map fun r=>if 1≤ r && 2*r+2 - t≤ n then ((vu n t r idx a1.toNat:ℚ) / (mN n:ℚ))*vn V t r else 0).sum).sum=
     ((L.map fun t=>((List.range (n / 2+1)).map fun r=>if 1≤ r∧2*r+2 - t≤ n then
      vb A t r*iComb (2 - (t:ℤ)) ((idx:ℤ) - (t:ℤ))*
      iComb ((n:ℤ) - 2 - 2*(r:ℤ)+(t:ℤ)) ((a1.toNat - 2:ℤ) - (r:ℤ) - (idx:ℤ)+(t:ℤ)) else 0).sum).sum:ℚ) / (2*(mN n:ℚ)):=fun L hL=>by
     induction L with | nil=>simp | cons t tl ih=>
      simp only[qmc,qsc,hk t (hL t (by simp)),ih (fun t' ht' =>hL t' (by simp[ht'])),nca];ring
    exact ho [0,1,2] fun _ h=>h
   have hq:(2*((zL n a1.toNat).map fun p=>(if idx=0 then p.1*(p.1 - 1) / 2 else if idx=1 then p.1*p.2 else p.2*(p.2 - 1) / 2)*zCount A a1.toNat p.1 p.2).sum:ℚ)=
    ((([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
     if 1≤ r∧2*r+2 - t≤ n then
      vb A t r*iComb (2 - (t:ℤ)) ((idx:ℤ) - (t:ℤ))*
      iComb ((n:ℤ) - 2 - 2*(r:ℤ)+(t:ℤ)) ((a1.toNat - 2:ℤ) - (r:ℤ) - (idx:ℤ)+(t:ℤ))
     else 0).sum).sum:ℚ):=by exact_mod_cast hL2
   rw[hi,hj];rw[← hq];ring
  rcases h3840 with rfl | rfl | rfl
  · rw[if_pos (by decide:v4 38=true)];dsimp only[v2];simp only[l];simpa using he 0 (by omega)
  · rw[if_pos (by decide:v4 39=true)];dsimp only[v2];simp only[l];simpa using he 1 (by omega)
  · rw[if_pos (by decide:v4 40=true)];dsimp only[v2];simp only[l];simpa using he 2 (by omega)
 ·
  have o:=by simpa[qba,dq] using hdom
  have ha:2≤ a1.toNat:=by dsimp[vq,V,mV] at o;omega
  have hb:a1.toNat≤ n:=by dsimp[vr,V,mV] at o;omega
  rw[if_pos (by decide:v4 41=true)];dsimp only[v2];simp only[l];have h:=hsumZ_eq a1.toNat (fun x _ => x);have hp:=(w6 hA hinj ha hb).1;rw[h,show ((zL n a1.toNat).map fun p=>p.1*zCount A a1.toNat p.1 p.2).sum=n*Nat.choose (n - 1) (a1.toNat - 2) from hp];push_cast;ring
 ·
  have o:=by simpa[qba,dq] using hdom
  have ha:2≤ a1.toNat:=by dsimp[vq,V,mV] at o;omega
  have hb:a1.toNat≤ n:=by dsimp[vr,V,mV] at o;omega
  rw[if_pos (by decide:v4 42=true)];dsimp only[v2];simp only[l];have h:=hsumZ_eq a1.toNat (fun _ y=>y);have hp:=(w6 hA hinj ha hb).2;rw[h,show ((zL n a1.toNat).map fun p=>p.2*zCount A a1.toNat p.1 p.2).sum=(if 1≤ a1.toNat - 2 then n*Nat.choose (n - 1) (a1.toNat - 3) else 0) from hp];by_cases hh:1≤ a1.toNat - 2
  · simp only[hh,itt];rw[show a1.toNat - 2 - 1=a1.toNat - 3 by omega];push_cast;ring
  · simp only[hh,itf];norm_num
 ·
  have o:=by simpa[qba,dq] using hdom
  have ha:2≤ a1.toNat:=by dsimp[vq,V,mV] at o;omega
  have hb:a1.toNat≤ n:=by dsimp[vr,V,mV] at o;omega
  rw[if_neg (by decide:¬ v4 43=true)];dsimp only[v2];simp only[l];have hL3:=ww hA hinj ha hb;rw[vB,za0]
  have hl:∀ L:List ℕ,(L.map fun x=>(1:ℚ)*V.v a1.toNat x).sum=((L.map fun x=>vl A a1.toNat x).sum:ℚ) / ((n:ℚ)*(mN n:ℚ)):=fun L=>by
   induction L with | nil=>simp | cons x tl ih=>simp only[qmc,qsc,ih,nca];dsimp[V,mV];ring
  rw[hl];have hq:(((xV n a1.toNat).map fun x=>vl A a1.toNat x).sum:ℚ)+(n:ℚ)*Nat.choose (n - 1) (a1.toNat - 2)+(n:ℚ)*#(lK A (a1.toNat - 1))≤
   (n:ℚ)*#(lK A a1.toNat):=by exact_mod_cast hL3
  have:-V.U a1.toNat+V.U (a1.toNat - 1)+((xV n a1.toNat).map fun x=>vl A a1.toNat x).sum / ((n:ℚ)*(mN n:ℚ))+(Nat.choose (n - 1) (a1.toNat - 2):ℚ) / (mN n:ℚ)=
   ((((xV n a1.toNat).map fun x=>vl A a1.toNat x).sum:ℚ)+(n:ℚ)*Nat.choose (n - 1) (a1.toNat - 2)+(n:ℚ)*#(lK A (a1.toNat - 1)) - (n:ℚ)*#(lK A a1.toNat)) / ((n:ℚ)*(mN n:ℚ)):=by dsimp[V,mV];rw[show (#A:ℚ)=(n:ℚ) from rfl,show (mN #A:ℚ)=(mN n:ℚ) from rfl];field_simp[b.ne',j.ne'];ring
  rw[this];exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
 ·
  have o:=by simpa[qba,dq] using hdom
  have ha:2≤ a1.toNat:=by dsimp[vq,V,mV] at o;omega
  have hb:a1.toNat≤ n:=by dsimp[vr,V,mV] at o;omega
  rw[if_pos (by decide:v4 44=true)];dsimp only[v2];simp only[l];have hL4:=wg hA hinj ha hb;rw[vB,za0]
  have hl:∀ L:List ℕ,(L.map fun x=>((n*x:ℕ):ℚ)*V.v a1.toNat x).sum=((L.map fun x=>x*vl A a1.toNat x).sum:ℚ) / (mN n:ℚ):=fun L=>by
   induction L with | nil=>simp | cons x tl ih=>simp only[qmc,qsc,nca];rw[ih];push_cast;dsimp[V,mV];rw[show (#A:ℚ)=(n:ℚ) from rfl,show (mN #A:ℚ)=(mN n:ℚ) from rfl];field_simp[b.ne',j.ne']
  rw[hl,← hL4];have hu:((n*Nat.choose (n - 1) (a1.toNat - 2)*(n - (a1.toNat - 1)):ℕ):ℚ)=
   (n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (a1.toNat - 1 - 1):ℚ):=by
   have:=wG ha hb
   have h1:n*Nat.choose (n - 1) (a1.toNat - 2)*(n - (a1.toNat - 1))=n*(n - 1)*Nat.choose (n - 2) (a1.toNat - 2):=by
    rw[mul_assoc,this,← mul_assoc]
   rw[show a1.toNat - 1 - 1=a1.toNat - 2 by omega];exact_mod_cast h1
  have hch_pos:(0:ℚ)<(n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (a1.toNat - 1 - 1):ℚ):=by
   have:0< Nat.choose (n - 2) (a1.toNat - 1 - 1):=Nat.choose_pos (by omega)
   have:0< n - 1:=by omega
   positivity
  rw[hu];dsimp[V,mV];rw[show (#A:ℚ)=(n:ℚ) from rfl,show ((#A - 1:ℕ):ℚ)=((n - 1:ℕ):ℚ) from rfl,show (Nat.choose (#A - 2) (a1.toNat - 1 - 1):ℚ)=(Nat.choose (n - 2) (a1.toNat - 1 - 1):ℚ) from rfl,show (mN #A:ℚ)=(mN n:ℚ) from rfl]
  have hv:((n - 1:ℕ):ℚ)≠0:=by exact_mod_cast (by omega:n - 1≠0)
  have hw:(Nat.choose (n - 2) (a1.toNat - 1 - 1):ℚ)≠0:=by exact_mod_cast (Nat.choose_pos (by omega:a1.toNat - 1 - 1≤ n - 2)).ne'
  field_simp[b.ne',j.ne',hv,hw];ring
 ·
  have hx:=by simpa[qba,dq] using hdom
  have hy:1≤ a1.toNat:=by dsimp[vq,V,mV] at hx;omega
  have hz:a1.toNat≤ n - 1:=by dsimp[vq,V,mV] at hx;omega
  set k:=a1.toNat
  rw[if_neg (by decide:¬ v4 45=true)];dsimp only[v2];simp only[l,bft,itf];have hL5:=wz hA hy hz;have hce:=(wb hA hinj hy hz).1
  have hac:0< Nat.choose (n - 2) (k - 1):=Nat.choose_pos (by omega)
  have had:(0:ℚ)<(n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ):=by
   have:0< n - 1:=by omega
   positivity
  rw[vt,za0];have hae:((List.range (n / 2+1)).map fun r=>if 1≤ r && 2*r+2≤ n then vD n k r 1*vn V 0 r else 0).sum=
   (((List.range (n / 2+1)).map fun r=>if 1≤ r∧2*r+2≤ n then vb A 0 r*iComb ((n:ℤ) - 2 - 2*(r:ℤ)) ((k:ℤ) - 1 - (r:ℤ)) else 0).sum:ℚ) /
   ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)):=by
   induction (List.range (n / 2+1)) with | nil=>simp | cons r tl ih=>
    simp only[qba,dq] at ih;simp only[qmc,qsc,qba,dq,nca];rw[ih];by_cases hc:1≤ r∧2*r+2≤ n
    · rw[if_pos hc,if_pos hc]
      rw[hrExpr_eq 0 r (by omega) hc.1 (by omega)];unfold vD
      simp only[show (Nat.choose (n - 2) (k - 1)== 0)=false by simp[Nat.ne_of_gt hac],bft,itf]
      have hd2:2*(d:ℚ)=(n:ℚ)*((n - 1:ℕ):ℚ):=by
       have:2*d=n*(n - 1):=by rw[hd_eq,offDiag_card,Nat.mul_sub_one]
       exact_mod_cast this
      have hn:(2:ℚ)^(2*r)=(4:ℚ)^r:=by rw[show (4:ℚ)=2^2 by norm_num,← pow_mul]
      rw[hd2];push_cast;rw[hn];field_simp[g.ne',b.ne',had.ne']
    · rw[if_neg hc,if_neg hc];simp
  rw[hae];have hsym:Nat.choose (n - 2) (n - k - 1)=Nat.choose (n - 2) (k - 1):=wD hy hz
  set E5:ℚ:=(((List.range (n / 2+1)).map fun r=>if 1≤ r∧2*r+2≤ n then vb A 0 r*iComb ((n:ℤ) - 2 - 2*(r:ℤ)) ((k:ℤ) - 1 - (r:ℤ)) else 0).sum:ℚ)
  have hL5':n*(n - 1)*Nat.choose (n - 2) (k - 1)≤ v9 A k+v9 A (n - k)+
   ((List.range (n / 2+1)).map fun r=>if 1≤ r∧2*r+2≤ n then vb A 0 r*iComb ((n:ℤ) - 2 - 2*(r:ℤ)) ((k:ℤ) - 1 - (r:ℤ)) else 0).sum:=by
   dsimp only at hL5;rw[hce] at hL5;have hai:∀ r:ℕ,Int.subNatNat n 2 - (2*r:ℕ)=(n:ℤ) - 2 - 2*(r:ℤ)∧Int.subNatNat (k - 1) r=(k:ℤ) - 1 - (r:ℤ):=
    fun r=>⟨by simp[Int.subNatNat_eq_coe],by simp[Int.subNatNat_eq_coe];omega⟩
   simpa only[hai,Nat.cast_mul,nco] using hL5
  have hq:(n:ℚ)*((n - 1:ℕ):ℚ)*Nat.choose (n - 2) (k - 1)≤(v9 A k:ℚ)+v9 A (n - k)+E5:=by
   simpa only[nca,Nat.cast_mul] using (Nat.cast_le (α:=ℚ)).mpr hL5'
  have hqn:V.q (n - k)=(v9 A (n - k):ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)):=by
   dsimp[V,mV];rw[hsym]
  rw[hqn];dsimp[V,mV];rw[show (#A:ℚ)=(n:ℚ) from rfl,show ((#A - 1:ℕ):ℚ)=((n - 1:ℕ):ℚ) from rfl,
   show (Nat.choose (#A - 2) (k - 1):ℚ)=(Nat.choose (n - 2) (k - 1):ℚ) from rfl]
  have hn1:((n - 1:ℕ):ℚ)≠0:=by exact_mod_cast (by omega:n - 1≠0)
  have hrw:-(v9 A k:ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)) -
   (v9 A (n - k):ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)) -
   E5 / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ))+1=
   ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ) - (v9 A k:ℚ) - v9 A (n - k) - E5) /
   ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)):=by field_simp[had.ne',hn1];ring
  rw[show -((v9 A k:ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)))=-(v9 A k:ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)) by ring]
  rw[hrw];exact div_nonpos_of_nonpos_of_nonneg (by linarith) had.le
 ·
  have hx:=by simpa[qba,dq] using hdom
  have hk2:2≤ a1.toNat:=by dsimp[vq,V,mV] at hx;omega
  have hz:a1.toNat≤ n - 1:=by dsimp[vq,V,mV] at hx;omega
  set k:=a1.toNat
  rw[if_neg (by decide:¬ v4 46=true)];dsimp only[v2];simp only[l,itt];have hL6:=ws hA hk2 hz
  have hce:=(wb hA hinj (by omega:1≤ k) hz).2
  have hac:0< Nat.choose (n - 2) (k - 1):=Nat.choose_pos (by omega)
  have had:(0:ℚ)<(n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ):=by
   have:0< n - 1:=by omega
   positivity
  rw[vt,za0];have hae:((List.range (n / 2+1)).map fun r=>if 1≤ r && 2*r+2≤ n then vD n k r r*vn V 0 r else 0).sum=
   (((List.range (n / 2+1)).map fun r=>if 1≤ r∧2*r+2≤ n then r*vb A 0 r*iComb ((n:ℤ) - 2 - 2*(r:ℤ)) ((k:ℤ) - 1 - (r:ℤ)) else 0).sum:ℚ) /
   ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)):=by
   induction (List.range (n / 2+1)) with | nil=>simp | cons r tl ih=>
    simp only[qba,dq] at ih;simp only[qmc,qsc,qba,dq,nca];rw[ih];by_cases hc:1≤ r∧2*r+2≤ n
    · rw[if_pos hc,if_pos hc]
      rw[hrExpr_eq 0 r (by omega) hc.1 (by omega)];unfold vD
      simp only[show (Nat.choose (n - 2) (k - 1)== 0)=false by simp[Nat.ne_of_gt hac],bft,itf]
      have hd2:2*(d:ℚ)=(n:ℚ)*((n - 1:ℕ):ℚ):=by
       have:2*d=n*(n - 1):=by rw[hd_eq,offDiag_card,Nat.mul_sub_one]
       exact_mod_cast this
      have hn:(2:ℚ)^(2*r)=(4:ℚ)^r:=by rw[show (4:ℚ)=2^2 by norm_num,← pow_mul]
      rw[hd2];push_cast;rw[hn];field_simp[g.ne',b.ne',had.ne']
    · rw[if_neg hc,if_neg hc];simp
  rw[hae]
  have hao:((k - 1:ℕ):ℚ)*V.q (k - 1)=((n - k:ℕ):ℚ)*(v9 A (k - 1):ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)):=by
   have hc1:0< Nat.choose (n - 2) (k - 2):=Nat.choose_pos (by omega)
   have hst:=wA hk2 hz
   dsimp[V,mV];rw[show k - 1 - 1=k - 2 by omega,show (#A:ℚ)=(n:ℚ) from rfl,show ((#A - 1:ℕ):ℚ)=((n - 1:ℕ):ℚ) from rfl,show Nat.choose (#A - 2) (k - 2)=Nat.choose (n - 2) (k - 2) from rfl]
   have hstQ:((k - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)=((n - k:ℕ):ℚ)*(Nat.choose (n - 2) (k - 2):ℚ):=by exact_mod_cast hst
   have hn1:((n - 1:ℕ):ℚ)≠0:=by exact_mod_cast (by omega:n - 1≠0)
   have has:(Nat.choose (n - 2) (k - 2):ℚ)≠0:=by exact_mod_cast hc1.ne'
   have hat:(Nat.choose (n - 2) (k - 1):ℚ)≠0:=by exact_mod_cast hac.ne'
   calc ((k - 1:ℕ):ℚ)*((v9 A (k - 1):ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 2):ℚ)))
       =(v9 A (k - 1):ℚ)*(((k - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 2):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)):=by field_simp[b.ne',hn1,has,hat]
     _ = (v9 A (k - 1):ℚ)*(((n - k:ℕ):ℚ)*(Nat.choose (n - 2) (k - 2):ℚ)) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 2):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)):=by rw[hstQ]
     _ = ((n - k:ℕ):ℚ)*(v9 A (k - 1):ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)):=by field_simp[b.ne',hn1,has,hat]
  set E6:ℚ:=(((List.range (n / 2+1)).map fun r=>if 1≤ r∧2*r+2≤ n then r*vb A 0 r*iComb ((n:ℤ) - 2 - 2*(r:ℤ)) ((k:ℤ) - 1 - (r:ℤ)) else 0).sum:ℚ)
  have hL6':(k - 1)*v9 A k+
   ((List.range (n / 2+1)).map fun r=>if 1≤ r∧2*r+2≤ n then r*vb A 0 r*iComb ((n:ℤ) - 2 - 2*(r:ℤ)) ((k:ℤ) - 1 - (r:ℤ)) else 0).sum≤(n - k)*v9 A (k - 1):=by
   dsimp only at hL6;rw[hce] at hL6;have hai:∀ r:ℕ,Int.subNatNat n 2 - (2*r:ℕ)=(n:ℤ) - 2 - 2*(r:ℤ)∧Int.subNatNat k 1 - (r:ℤ)=(k:ℤ) - 1 - (r:ℤ):=
    fun r=>⟨by simp[Int.subNatNat_eq_coe],by simp[Int.subNatNat_eq_coe]⟩
   simpa only[hai,Nat.cast_mul,nco] using hL6
  have hq:((k - 1:ℕ):ℚ)*(v9 A k:ℚ)+E6≤((n - k:ℕ):ℚ)*(v9 A (k - 1):ℚ):=by
   simpa only[nca,Nat.cast_mul] using (Nat.cast_le (α:=ℚ)).mpr hL6'
  rw[neg_mul,hao];dsimp[V,mV];rw[show (#A:ℚ)=(n:ℚ) from rfl,show ((#A - 1:ℕ):ℚ)=((n - 1:ℕ):ℚ) from rfl,
   show (Nat.choose (#A - 2) (k - 1):ℚ)=(Nat.choose (n - 2) (k - 1):ℚ) from rfl]
  change -(((n - k:ℕ):ℚ)*(v9 A (k - 1):ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)))+
   ((k - 1:ℕ):ℚ)*((v9 A k:ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)))+
   E6 / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ))≤0
  have hrw:-(((n - k:ℕ):ℚ)*(v9 A (k - 1):ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)))+
   ((k - 1:ℕ):ℚ)*((v9 A k:ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)))+
   E6 / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ))=
   (((k - 1:ℕ):ℚ)*(v9 A k:ℚ)+E6 - ((n - k:ℕ):ℚ)*(v9 A (k - 1):ℚ)) /
   ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)):=by ring
  rw[hrw];exact div_nonpos_of_nonpos_of_nonneg (by linarith) had.le
 ·
  rw[if_pos (by decide:v4 47=true)];dsimp only[v2];simp only[l];rw[show vw V=(6*(#c6:ℚ)) / (d:ℚ) from hi6_eq,show V.H=(#c6:ℚ) from rfl]
  have hdne:(d:ℚ)≠0:=by have h2le:2≤ n*(n - 1):=Nat.le_trans (by decide:2≤6*5) (Nat.mul_le_mul hlo (by omega));exact_mod_cast (Nat.div_pos h2le (by decide:0<2):0< d).ne'
  field_simp[hdne];ring
 ·
  have hlt2:hFix<2:=by
   have hd':decide (#A≤14)=true∧decide (hFix<2)=true:=by convert (qba _ _).mp (by simpa only[V,mV] using hdom) using 2;all_goals first | rfl | exact congrArg (·=true) (by congr 1;apply Subsingleton.elim)
   exact dq.mp hd'.2
  rw[if_pos (by decide:v4 48=true)];dsimp only[v2];simp only[l]
  have hHeq:#c6=hFix:=by
   rcases hCh with h | h
   · exact h.symm
   · omega
  have hVH:V.H=(#c6:ℚ):=rfl;have hVf:V.hFix=hFix:=rfl;rw[hVH,hVf,hHeq];ring
set_option maxHeartbeats 1600000 in
lemma mG {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 (hlo:6≤#A) (hhi:#A≤99) (hM:M<2^#A) (hno4:nD A)
 (hFix uWin:ℕ)
 (hCh:hFix=#((univ:Finset (ZMod M)).filter fun c=>#(dom A c)=6)∨hFix=2)
 (hd6:∀ c:ZMod M,#(dom A c)≤6)
 (hE:let c4:=(univ:Finset (ZMod M)).filter fun c=>#(dom A c)=4;
  let c5:=(univ:Finset (ZMod M)).filter fun c=>#(dom A c)=5;
  let c6:=(univ:Finset (ZMod M)).filter fun c=>#(dom A c)=6;
  tS A≤#(oP A 1 2)∧#(oP A 1 4)≤#(oP A (-1) 4)∧
  #(oP A 1 3)≤#(oP A (-1) 3)∧#(oP A 1 2) - tS A≤#(oP A (-1) 2)∧
  2*tS A≤3*(#(oP A (-1) 4) - #(oP A 1 4))∧
  (∀ j:ℕ,2≤ j→ j≤4→ ∑ p∈oP A (-1) (j:ℤ),∑ r∈(hX A p.1 p.2).filter (fun r=>eT p.1 p.2 r=0),(1:ℚ) / (4:ℚ)^#r.1≤(1 / (2:ℚ)^(j+2))*((#(oP A (-1) (j:ℤ)):ℚ) - (#(oP A 1 (j:ℤ)):ℚ)+(if j=2 then (tS A:ℚ) else 0)))∧
  5*#c5=#(oP A (-1) 4) - #(oP A 1 4)+2*#(oP A 1 3)+tS A∧
  6*#c6=#(oP A (-1) 5)+2*#(oP A 1 4)∧
  #(oP A (-1) 3) - #(oP A 1 3)+2*(#(oP A 1 2) - tS A)≤4*#c4∧
  3*(#(oP A (-1) 3)+#(oP A 1 3)+#(oP A (-1) 4)+#(oP A 1 4)+#(oP A (-1) 5))+(#(oP A (-1) 2)+#(oP A 1 2))≤3*#A∧
  5*#c5+6*#c6≤#A∧
  (#A≤7→3*(#(oP A (-1) 4) - #(oP A 1 4))+#(oP A 1 3)=2*tS A)∧
  (#A≤9→#c6=0)∧(#A≤14→#c6≤1)∧
  (#A≤12→(#A / 5)*#c6+#c5≤#A / 5)∧
  (10≤#A→#A≤12→(12 - #A)*#c6≤#(oP A 1 4))∧
  (#A=10→8*#c6+4*#c4≤8)∧(#A=10→#(oP A (-1) 2)+27*#c6≤30))
 (hS95:let c6:=(univ:Finset (ZMod M)).filter fun c=>#(dom A c)=6;
  let B4:=#(oP A 1 4);
  let L (s a b:ℕ):=#((univ:Finset (ZMod M)).filter fun z=>a≤#(pL A s z)∧b≤#(tL A s z));
  (#A=10→4*#c6≤ L 5 4 0∧10*#c6≤ L 5 3 1∧8*#c6≤ L 6 4 0)∧
  (#A=12→36*#c6≤ L 6 4 0+10*B4)) :
 mF (mV A hFix uWin):=by
 set n:=#A
 set d:=medD n
 have e:2*d=#A.offDiag:=by
  have l:#A.offDiag=n*n - n:=by rw[offDiag_card]
  have o:n*(n - 1)=n*n - n:=by cases hn:n with | zero=>simp | succ k=>simp[Nat.mul_succ]
  have q:2∣n*(n - 1):=by
   rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
   · exact ⟨k*(2*k - 1),by rw[hk];ring⟩
   · exact ⟨(2*k+1)*k,by rw[hk];simp;ring⟩
  rw[l,← o];exact Nat.mul_div_cancel' q
 have u:0< d:=by
  have h6:6≤ n:=hlo
  have w:2≤ n*(n - 1):=calc 2≤6*1:=by decide
   _≤ n*(n - 1):=Nat.mul_le_mul h6 (by omega)
  exact Nat.div_pos w (by decide)
 have he:(0:ℚ)<(d:ℚ):=by exact_mod_cast u
 have hf:(0:ℚ)<(n:ℚ):=by exact_mod_cast (by omega:0< n)
 have hf:(0:ℚ)<(n:ℚ):=by exact_mod_cast (by omega:0< n)
 have u:0< d:=Nat.div_pos (Nat.le_trans (by decide:2≤6*5) (Nat.mul_le_mul hlo (by omega))) (by decide:0<2)
 have he:(0:ℚ)<(d:ℚ):=by exact_mod_cast u
 have hg:(0:ℚ)<(mN n:ℚ):=by dsimp[mN];positivity
 have hh:0< M:=NeZero.pos M
 let c4:=(univ:Finset (ZMod M)).filter fun c=>#(dom A c)=4
 let c5:=(univ:Finset (ZMod M)).filter fun c=>#(dom A c)=5
 let c6:=(univ:Finset (ZMod M)).filter fun c=>#(dom A c)=6
 rcases hE with ⟨hT_B2,hB4_V4,hB3_V3,hB2_V2,h2T_V4,hE9_prop,
  h5c5,h6c6,h4c4,hE11_pairs,hE11_c56,
  hE12_7,hE12_9,hE12_14,hE12_12,hE12_1012,hE12_10_4,hE12_10_V2⟩
 let V:MedVars:=mV A hFix uWin
 have hi:∀ m j:ℤ,1≤ j→ V.p m j=(#(oP A m j):ℚ) / (d:ℚ):=fun m j hj=>by
  change (#(v3 A m j):ℚ) / (2*(d:ℚ))=_;rw[wc hA hinj hj];push_cast;field_simp[he.ne']
 have ho:∀ m j:ℤ,1≤ j→∀ t r:ℕ,
  V.x m j t r=(∑ p∈oP A m j,v6 A p t r) / (d:ℚ):=fun m j hj t r=>by
  change (∑ p∈v3 A m j,v6 A p t r) / (2*(d:ℚ))=_;rw[wy hA hinj hj t r];field_simp[he.ne']
 have hu:∀ t r:ℕ,t≤2→1≤ r→2*r+2 - t≤ n→
  vn V t r=(vb A t r:ℚ) / (2*(d:ℚ)*(4:ℚ)^r):=fun t r ht2 hr1 hrt=>by
  unfold vn;by_cases h1:r=1
  · subst h1;simp only[beq_self_eq_true,itt];rw[vB,za0];have hy:((vc.filter (·.1== (t:ℤ))).map fun c=>V.p c.1 c.2).sum=
     (#(A.offDiag.filter fun p=>mT A p.1 p.2=(t:ℤ)):ℚ) / (2*(d:ℚ)):=by
     have hnd:(vc.filter (·.1== (t:ℤ))).Nodup:=
      (by decide:vc.Nodup).filter _
     have l:#(A.offDiag.filter fun p=>mT A p.1 p.2=(t:ℤ))=
      ((vc.filter (·.1== (t:ℤ))).map fun c=>#(v3 A c.1 c.2)).sum:=by
      rw[← List.sum_toFinset _ hnd];rw[← card_biUnion]
      · congr 1;ext ⟨b,a⟩;simp only[mf,mem_biUnion,List.mem_toFinset,List.mem_filter,beq_iff_eq,v3]
        constructor
        · rintro ⟨hodd,hm⟩;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have hcm:=pair_class_mem hA hinj hM hno4 hd6 hbA haA hba
          exact ⟨(mT A b a,pJ A b a),⟨by simpa[vc] using hcm,hm⟩,hodd,rfl,rfl⟩
        · rintro ⟨⟨m',j' ⟩,⟨_,rfl⟩,hodd,hm,_⟩;exact ⟨hodd,hm⟩
      · intro c1 _ c2 _ hne;refine dl.mpr fun p h1 h2=>hne ?_;have ⟨_,hm1,hj1⟩:=mf.mp h1;have ⟨_,hm2,hj2⟩:=mf.mp h2;exact Prod.ext (hm1.symm.trans hm2) (hj1.symm.trans hj2)
     have:∀ (L:List (ℤ×ℤ)),(L.map fun c=>(#(v3 A c.1 c.2):ℚ) / (2*(d:ℚ))).sum=
      ((L.map fun c=>#(v3 A c.1 c.2)).sum:ℚ) / (2*(d:ℚ)):=fun L=>by
      induction L with
      | nil=>simp
      | cons a tl ih=>simp only[qmc,qsc,ih,nca];ring
     rw[l];exact this _
    rw[hy,wd hA hinj t];norm_num;ring
  · have hr2:2≤ r:=by omega
    simp only[show (r== 1)=false by simp[h1],bft,itf];rw[vt,za0]
    have hnd:vp.Nodup:=by decide
    have hord:vb A t r=
     (vp.map fun c=>if v5 n c.1 c.2 t r then
      ∑ p∈v3 A c.1 c.2,#((hX A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=t)
      else 0).sum:=by
     have hae:(vp.map fun c=>if v5 n c.1 c.2 t r then
      ∑ p∈v3 A c.1 c.2,#((hX A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=t)
      else 0).sum=
      (vp.map fun c=>
       ∑ p∈v3 A c.1 c.2,#((hX A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=t)).sum:=by
      congr 1;refine mcl fun c hc=>?_;by_cases hv:v5 n c.1 c.2 t r=true
      · simp[hv]
      · rw[if_neg hv]
        have haf:(∑ p∈v3 A c.1 c.2,#((hX A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=t))=0:=
         sum_eq_zero fun p hp=>by
          rw[cez,filter_eq_empty_iff];intro row hrow ⟨hr_eq,ht_eq⟩;have ⟨hodd,hm_eq,hj_eq⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd
          have hag:mT A p.1 p.2=-1∨mT A p.1 p.2=0:=by
           rw[hm_eq];simp only[vp,List.mem_cons,List.not_mem_nil,or_false] at hc;rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          have hv':=vJ hA hinj hbA haA hba hrow hag;rw[hm_eq,hj_eq,ht_eq,hr_eq] at hv';exact hv hv'
        exact_mod_cast haf.symm
     rw[hae,← List.sum_toFinset _ hnd];unfold vb;have hai:(vp.toFinset:Set (ℤ×ℤ)).PairwiseDisjoint (fun c=>v3 A c.1 c.2):=fun c1 _ c2 _ hne=>
      dl.mpr fun p h1 h2=>hne (Prod.ext
       ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1)
       ((mf.mp h1).2.2.symm.trans (mf.mp h2).2.2))
     rw[← sum_biUnion hai]
     have haj:vp.toFinset.biUnion (fun c=>v3 A c.1 c.2)⊆A.offDiag:=fun p hp=>by
      rcases mem_biUnion.mp hp with ⟨_,_,hpm⟩;exact (mf.mp hpm).1
     rw[sum_subset haj]
     · refine sum_congr rfl fun p _ => ?_;congr 1;ext row;simp only[mf,hX]
       constructor
       · rintro ⟨hfe,hrc,htc⟩;exact ⟨⟨hfe,by omega⟩,hrc,htc⟩
       · rintro ⟨⟨hfe,_⟩,hrc,htc⟩;exact ⟨hfe,hrc,htc⟩
     · intro ⟨b,a⟩ hp hnot;have ⟨hbA,haA,hba⟩:=mo.mp hp;have hcm:=pair_class_mem hA hinj hM hno4 hd6 hbA haA hba
       have hak:mT A b a=1∨mT A b a=2:=by
        by_contra h12;push Not at h12
        have hal:(mT A b a,pJ A b a)∈vp:=by
         simp only[vc,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hcm;simp only[vp,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq];rcases hcm with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ |
          ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
         · exact oL ⟨h1,h2⟩
         · exact oR (oL ⟨h1,h2⟩)
         · exact oR (oR (oL ⟨h1,h2⟩))
         · exact oR (oR (oR (oL ⟨h1,h2⟩)))
         · exact oR (oR (oR (oR (oL ⟨h1,h2⟩))))
         · exact oR (oR (oR (oR (oR (oL ⟨h1,h2⟩)))))
         · exact oR (oR (oR (oR (oR (oR (oL ⟨h1,h2⟩))))))
         · exact oR (oR (oR (oR (oR (oR (oR (oL ⟨h1,h2⟩)))))))
         · exact oR (oR (oR (oR (oR (oR (oR (oR ⟨h1,h2⟩)))))))
         · exact absurd h1 h12.1
         · exact absurd h1 h12.1
         · exact absurd h1 h12.1
         · exact absurd h1 h12.1
         · exact absurd h1 h12.1
         · exact absurd h1 h12.2
         · exact absurd h1 h12.2
        exact hnot (mem_biUnion.mpr ⟨(mT A b a,pJ A b a),List.mem_toFinset.mpr hal,
         mf.mpr ⟨hp,rfl,rfl⟩⟩)
       refine cez.mpr (filter_eq_empty_iff.mpr fun row hrow ⟨hrc,_⟩=>?_)
       have ham:(mE A b a).Nonempty:=by
        unfold mT at hak;by_contra hno;rw[dif_neg hno] at hak;omega
       let r0:=Classical.choose ham
       have han:=(mf.mp (ccs ham)).1;have hao:=(mf.mp (ccs ham)).2
       have hap:1≤ eT b a r0:=by
        unfold mT at hak;rw[dif_pos ham] at hak;rcases hak with h1 | h2
        · have:(eT b a r0:ℤ)=1:=h1;omega
        · have:(eT b a r0:ℤ)=2:=h2;omega
       have haq:=(mf.mp han).2.2.2.1
       have har:r0≠ row:=fun h=>by
        have h1:#row.1=1:=by simpa[r0,h] using hao
        omega
       have ⟨hc1,hc2⟩:=(v7 hA hinj hbA haA hba).2.1 r0 han row (mf.mp hrow).1 har;rcases ce1.mp hao with ⟨x0,hx0⟩;rcases ce1.mp (haq.symm.trans hao) with ⟨y0,hy0⟩;rcases hc1 with ⟨z1,hz1⟩;rcases hc2 with ⟨z2,hz2⟩
       have has:x0∈row.2:=by have:=mem_inter.mp hz1;rw[hx0,ms] at this;exact this.1 ▸ this.2
       have hat:y0∈row.1:=by have:=mem_inter.mp hz2;rw[hy0,ms] at this;exact this.2 ▸ this.1
       have ⟨hb_nQ,ha_nP⟩:=vg hA hbA haA hba (mf.mp hrow).1;unfold eT at hap;rw[hx0,hy0] at hap;by_cases hbx:b=x0
       · exact hb_nQ (hbx ▸ has)
       · by_cases hay:a=y0
         · exact ha_nP (hay ▸ hat)
         · simp[hbx,hay] at hap
    have hau:∀ c:ℤ×ℤ,V.x c.1 c.2 t r=
     ((∑ p∈v3 A c.1 c.2,#((hX A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=t):ℕ):ℚ) / (2*(d:ℚ)*(4:ℚ)^r):=fun c=>by
     change (∑ p∈v3 A c.1 c.2,v6 A p t r) / (2*(d:ℚ))=_;have hs:∀ p∈v3 A c.1 c.2,v6 A p t r=
      (#((hX A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=t):ℚ) / (4:ℚ)^r:=fun p _ => by
      unfold v6;rw[sct,nsmul_eq_mul];ring
     rw[sum_congr rfl hs,← Finset.sum_div];push_cast;ring
    have hav:∀ L:List (ℤ×ℤ),
     (L.map fun c=>if v5 n c.1 c.2 t r then V.x c.1 c.2 t r else 0).sum=
     ((L.map fun c=>if v5 n c.1 c.2 t r then
      ∑ p∈v3 A c.1 c.2,#((hX A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=t)
      else 0).sum:ℚ) / (2*(d:ℚ)*(4:ℚ)^r):=fun L=>by
     induction L with
     | nil=>simp
     | cons a tl ih=>
      simp only[qmc,qsc,ih];split_ifs
      · rw[hau];push_cast;ring
      · simp
    rw[show V.n=n from rfl];rw[hav,hord]
 have haw:∀ m j:ℤ,(m=-1∨m=0)→
  [0,1,2].foldl (fun acc t=>
   (List.range (n / 2+1)).foldl (fun a r=>
    if v5 n m j t r then a+V.x m j t r else a) acc) 0=
  (∑ p∈v3 A m j,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1) / (2*(d:ℚ)):=fun m j hm=>by
  have haz:∀ (ts:List Nat) (init:ℚ),
   ts.foldl (fun acc t=>(List.range (n / 2+1)).foldl (fun a r=>if v5 n m j t r then a+V.x m j t r else a) acc) init=
   init+(ts.map fun t=>((List.range (n / 2+1)).map fun r=>if v5 n m j t r then V.x m j t r else 0).sum).sum:=by
   intro ts;induction ts with
   | nil=>intro init;simp
   | cons t tl ih=>intro init;simp only[List.foldl_cons,qmc,qsc];rw[vt,ih];ring
  rw[haz,za0];have hbb:∀ p∈v3 A m j,
   ∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1=
   (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
    if v5 n m j t r then ∑ row∈(hX A p.1 p.2).filter (fun row=>#row.1=r∧eT p.1 p.2 row=t),(1:ℚ) / (4:ℚ)^r else 0).sum).sum:=fun p hp=>by
   have ⟨hodd,hm_e,hj_e⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd
   let f (t r:ℕ):ℚ:= ∑ row∈(hX A p.1 p.2).filter (fun row=>#row.1=r∧eT p.1 p.2 row=t),(1:ℚ) / (4:ℚ)^r
   have hbc:∀ t∈([0,1,2]:List Nat),∀ r∈List.range (n / 2+1),
    (if v5 n m j t r then f t r else 0)=f t r:=fun t _ r _ => by
    by_cases hv:v5 n m j t r=true;· simp[hv]
    · simp only[hv,itf];symm;refine sum_eq_zero fun row hrow=>?_;have ⟨hhi',hr',ht' ⟩:=mf.mp hrow;have hv':=vJ hA hinj hbA haA hba hhi' (hm_e ▸ hm);rw[hm_e,hj_e,ht',hr'] at hv';exact absurd hv' hv
   have hbd:(([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>if v5 n m j t r then f t r else 0).sum).sum=
    (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>f t r).sum).sum:=by
    congr 1;refine mcl fun t ht=>by
     congr 1;exact mcl fun r hr=>hbc t ht r hr
   rw[hbd];have hbe:(([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>f t r).sum).sum=
    ∑ x∈(({0,1,2}:Finset ℕ)×ˢ (Finset.range (n / 2+1))),f x.1 x.2:=by
    rw[sum_product]
    have hl:∀ (g:ℕ→ℚ),∑ r∈Finset.range (n / 2+1),g r=((List.range (n / 2+1)).map g).sum:=fun g=>by
     rw[← List.sum_toFinset _ List.nodup_range];congr 1;ext r;simp
    simp only[sum_insert (by decide:(0:ℕ)∉({1,2}:Finset ℕ)),sum_insert (by decide:(1:ℕ)∉({2}:Finset ℕ)),ssn,qmc,List.map_nil,qsc,List.sum_nil,add_zero,hl]
   rw[hbe]
   symm
   rw[show ∑ x∈({0,1,2}:Finset ℕ)×ˢ Finset.range (n / 2+1),f x.1 x.2=
    ∑ row∈(({0,1,2}:Finset ℕ)×ˢ Finset.range (n / 2+1)).biUnion
     (fun x=>(hX A p.1 p.2).filter fun row=>#row.1=x.2∧eT p.1 p.2 row=x.1),(1:ℚ) / (4:ℚ)^#row.1 from by
    rw[sum_biUnion (fun x1 _ x2 _ hne=>dl.mpr fun row h1 h2=>hne (Prod.ext
     ((mf.mp h1).2.2.symm.trans (mf.mp h2).2.2)
     ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1)))]
    refine sum_congr rfl fun x _ => by
     dsimp only[f]
     exact sum_congr rfl fun row hr=>by rw[(mf.mp hr).2.1]]
   refine sum_congr ?_ (fun _ _ => rfl);ext row;simp only[mem_biUnion,mem_product,mn,ms,mem_range,mf]
   constructor
   · rintro ⟨_,_,hhi',_,_⟩;exact hhi'
   · intro hhi';have hv':=vJ hA hinj hbA haA hba hhi' (hm_e ▸ hm);simp only[v5,qba,dq] at hv'
     exact ⟨(eT p.1 p.2 row,#row.1),⟨by omega,by omega⟩,hhi',rfl,rfl⟩
  have hbf:∀ (L:List ℕ) (S:Finset (ZMod M×ZMod M)) (g:ℕ→ ZMod M×ZMod M→ℚ),
   (L.map fun x=> ∑ p∈S,g x p).sum= ∑ p∈S,(L.map fun x=>g x p).sum:=by
   intro L S g;induction L with
   | nil=>simp
   | cons a tl ih=>simp only[qmc,qsc,ih,← sad]
  change (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
   if v5 n m j t r then (∑ p∈v3 A m j,v6 A p t r) / (2*(d:ℚ)) else 0).sum).sum=_
  simp_rw[show ∀ t r,(if v5 n m j t r then (∑ p∈v3 A m j,v6 A p t r) / (2*(d:ℚ)) else 0)=
   (∑ p∈v3 A m j,if v5 n m j t r then v6 A p t r else 0) / (2*(d:ℚ)) by
    intro t r;split_ifs <;> simp]
  have hbg:∀ (L:List ℕ) (g:ℕ→ℚ) (c:ℚ),(L.map fun x=>g x / c).sum=(L.map g).sum / c:=by
   intro L g c;induction L with | nil=>simp | cons a tl ih=>simp only[qmc,qsc,ih];ring
  have hbh:∀ (t:ℕ),((List.range (n / 2+1)).map fun r=>(∑ p∈v3 A m j,if v5 n m j t r then v6 A p t r else 0) / (2*(d:ℚ))).sum=
   ((List.range (n / 2+1)).map fun r=> ∑ p∈v3 A m j,if v5 n m j t r then v6 A p t r else 0).sum / (2*(d:ℚ)):=
   fun _ => hbg _ _ _
  rw[show (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
   (∑ p∈v3 A m j,if v5 n m j t r then v6 A p t r else 0) / (2*(d:ℚ))).sum).sum=
   (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
    ∑ p∈v3 A m j,if v5 n m j t r then v6 A p t r else 0).sum / (2*(d:ℚ))).sum from
   congrArg List.sum (mcl fun t _ => hbh t)]
  rw[hbg];rw[show (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
   ∑ p∈v3 A m j,if v5 n m j t r then v6 A p t r else 0).sum).sum=
   (([0,1,2]:List Nat).map fun t=> ∑ p∈v3 A m j,
    ((List.range (n / 2+1)).map fun r=>if v5 n m j t r then v6 A p t r else 0).sum).sum from
   congrArg List.sum (mcl fun t _ => hbf (List.range (n / 2+1)) (v3 A m j) _)]
  rw[hbf [0,1,2] (v3 A m j) _];exact congrArg (· / (2*(d:ℚ))) (sum_congr rfl fun p hp=>(hbb p hp).symm)
 have hbi:∀ m j:ℤ,(m=-1∨m=0)→1≤ j→
  [0,1,2].foldl (fun acc t=>
   (List.range (n / 2+1)).foldl (fun a r=>
    if v5 n m j t r then a+V.x m j t r else a) acc) 0=
  (∑ p∈oP A m j,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1) / (d:ℚ):=fun m j hm hj1=>by
  rw[haw m j hm];have h2: ∑ p∈v3 A m j,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1=
   2* ∑ p∈oP A m j,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1:=by
   let S1:=oP A m j
   let S2:=(v3 A m j).filter fun p=>¬ (oA A p.1 p.2).Nonempty
   have hbj:S1=(v3 A m j).filter fun p=>(oA A p.1 p.2).Nonempty:=by
    ext p;simp[S1,oP,v3,and_assoc]
   rw[← sum_filter_add_sum_filter_not (v3 A m j) (fun p=>(oA A p.1 p.2).Nonempty),← hbj];have hbij: ∑ p∈S2,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1=
    ∑ p∈S1,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1:=
    sum_bij (fun p _ => p.swap)
     (fun ⟨b,a⟩ hp=>by
      have ⟨hpMJ,hbl⟩:=mf.mp hp;have ⟨hodd,hm',hpj⟩:=mf.mp hpMJ;have ⟨hbA,haA,hba⟩:=mo.mp hodd
      have hbk:(oA A a b).Nonempty:=by
       by_contra hno;unfold pJ at hpj
       simp[nne2.mp hbl,nne2.mp hno] at hpj;omega
      refine mf.mpr ⟨mo.mpr ⟨haA,hbA,hba.symm⟩,?_,?_,hbk⟩
      · dsimp[Prod.swap];rw[vx hA hinj hbA haA hba];exact hm'
      · dsimp[Prod.swap];rw[vz];exact hpj)
     (fun _ _ _ _ h=>Prod.swap_injective h)
     (fun ⟨a,b⟩ hp=>by
      have ⟨hodd,hm',hpj,hbk⟩:=mf.mp hp;have ⟨haA,hbA,hab⟩:=mo.mp hodd
      have hbl:¬ (oA A b a).Nonempty:=fun h1=>by
       unfold pJ at hpj;rw[if_pos ⟨hbk,h1⟩] at hpj;omega
      exact ⟨(b,a),mf.mpr ⟨mf.mpr ⟨mo.mpr ⟨hbA,haA,hab.symm⟩,
       by rw[vx hA hinj haA hbA hab];exact hm',by rw[vz];exact hpj⟩,hbl⟩,rfl⟩)
     (fun p _ => (wq p).symm)
   linarith
  rw[h2]
  have o:∀ (a b:ℚ),b≠0→2*a / (2*b)=a / b:=fun a b hb=>by field_simp[hb]
  exact o _ _ he.ne'
 have hbm:∀ m j:ℤ,(m=-1∨m=0)→∀ k:ℕ,2≤ k→
  ((4:ℚ)^k)*((if v5 n m j 0 k then V.x m j 0 k else 0)+
   (if v5 n m j 1 k then V.x m j 1 k else 0)+
   (if v5 n m j 2 k then V.x m j 2 k else 0))=
  (∑ p∈v3 A m j,(#((hX A p.1 p.2).filter fun row=>#row.1=k):ℚ)) / (2*(d:ℚ)):=fun m j hm k hk2=>by
  have hbb:∀ p∈v3 A m j,
   (#((hX A p.1 p.2).filter fun row=>#row.1=k):ℚ)=
   (4:ℚ)^k*((if v5 n m j 0 k then v6 A p 0 k else 0)+
    (if v5 n m j 1 k then v6 A p 1 k else 0)+
    (if v5 n m j 2 k then v6 A p 2 k else 0)):=fun p hp=>by
   have ⟨hodd,hm_e,hj_e⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have hau:∀ t:ℕ,(4:ℚ)^k*(if v5 n m j t k then v6 A p t k else 0)=
    (#((hX A p.1 p.2).filter fun row=>#row.1=k∧eT p.1 p.2 row=t):ℚ):=fun t=>by
    by_cases hv:v5 n m j t k=true
    · simp only[hv,itt];unfold v6;rw[sct,nsmul_eq_mul];field_simp[he.ne']
    · rw[if_neg hv,mul_zero];symm;norm_cast;rw[cez,filter_eq_empty_iff];intro row hrow ⟨hr',ht' ⟩;have hv':=vJ hA hinj hbA haA hba hrow (hm_e ▸ hm);rw[hm_e,hj_e,ht',hr'] at hv';exact hv hv'
   rw[mul_add,mul_add,hau 0,hau 1,hau 2]
   norm_cast
   have h012:(hX A p.1 p.2).filter (fun row=>#row.1=k)=
    ((hX A p.1 p.2).filter (fun row=>#row.1=k∧eT p.1 p.2 row=0))∪
    ((hX A p.1 p.2).filter (fun row=>#row.1=k∧eT p.1 p.2 row=1))∪
    ((hX A p.1 p.2).filter (fun row=>#row.1=k∧eT p.1 p.2 row=2)):=by
    ext row;simp only[mf,mu]
    constructor
    · rintro ⟨h1,h2⟩;have hle:eT p.1 p.2 row≤2:=by unfold eT;split_ifs <;> omega
      rcases (by omega:eT p.1 p.2 row=0∨eT p.1 p.2 row=1∨eT p.1 p.2 row=2) with h | h | h
      · exact oL (oL ⟨h1,h2,h⟩)
      · exact oL (oR ⟨h1,h2,h⟩)
      · exact oR ⟨h1,h2,h⟩
    · rintro ((⟨h1,h2,_⟩ | ⟨h1,h2,_⟩) | ⟨h1,h2,_⟩) <;> exact ⟨h1,h2⟩
   rw[h012,cud,cud]
   · exact dl.mpr fun r h1 h2=>by have:=(mf.mp h1).2.2;have:=(mf.mp h2).2.2;omega
   · exact dl.mpr fun r h1 h2=>by
      simp only[mu,mf] at h1
      have:=(mf.mp h2).2.2;rcases h1 with ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega
  rw[sum_congr rfl hbb,← mul_sum];have hs:∀ t:ℕ,(if v5 n m j t k then V.x m j t k else 0)=
   (∑ p∈v3 A m j,if v5 n m j t k then v6 A p t k else 0) / (2*(d:ℚ)):=fun t=>by
   by_cases hv:v5 n m j t k=true
   · simp only[hv,itt];rfl
   · simp only[hv,bft,itf,sum_const_zero,zero_div]
  rw[hs 0,hs 1,hs 2];simp_rw[sad];ring
 have hbp:∀ m j:ℤ,(m=-1∨m=0)→
  (16:ℚ)*((if v5 n m j 0 2 then V.x m j 0 2 else 0)+
   (if v5 n m j 1 2 then V.x m j 1 2 else 0)+
   (if v5 n m j 2 2 then V.x m j 2 2 else 0))=
  (∑ p∈v3 A m j,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)) / (2*(d:ℚ)):=fun m j hm=>by
  simpa only[show (4:ℚ)^2=16 by norm_num] using hbm m j hm 2 (by omega)
 have hbq:∀ m j:ℤ,(m=-1∨m=0)→
  (64:ℚ)*((if v5 n m j 0 3 then V.x m j 0 3 else 0)+
   (if v5 n m j 1 3 then V.x m j 1 3 else 0)+
   (if v5 n m j 2 3 then V.x m j 2 3 else 0))=
  (∑ p∈v3 A m j,(#((hX A p.1 p.2).filter fun row=>#row.1=3):ℚ)) / (2*(d:ℚ)):=fun m j hm=>by
  simpa only[show (4:ℚ)^3=64 by norm_num] using hbm m j hm 3 (by omega)
 have hbr:∀ s a b:ℕ,2≤ s→ s≤ n→0< a+b→
  (zL n s).foldl (fun acc p=>acc+(if a≤ p.1 && b≤ p.2 then 1 else 0)*V.Z s p.1 p.2) 0=
  (#((univ:Finset (ZMod M)).filter fun z=>a≤#(pL A s z)∧b≤#(tL A s z)):ℚ) / (mN n:ℚ):=by
  intro s a b hs2 hsn hpos_ab;rw[vB,za0];have l:#((univ:Finset (ZMod M)).filter fun z=>a≤#(pL A s z)∧b≤#(tL A s z))=
   ((zL n s).map fun p=>if a≤ p.1∧b≤ p.2 then zCount A s p.1 p.2 else 0).sum:=by
   rw[← List.sum_toFinset _ (w9 n s)];have hbs:(univ:Finset (ZMod M)).filter (fun z=>a≤#(pL A s z)∧b≤#(tL A s z))=
    ((zL n s).toFinset.filter fun p=>a≤ p.1∧b≤ p.2).biUnion fun p=>
     (lK A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2:=by
    ext z;simp only[mf,mem_univ,true_and,mem_biUnion,List.mem_toFinset]
    constructor
    · rintro ⟨ha,hb⟩
      have hzK:z∈lK A s:=by
       by_cases hpa:0<#(pL A s z)
       · rcases cp.mp hpa with ⟨p,hp⟩
         have ⟨hpA,V,hVp,hz' ⟩:p∈A∧∃ V∈(A.erase p).powersetCard (s - 2),2*p+ ∑ x∈V,x=z:=by
          simpa only[pL,mf] using hp
         have ⟨hVsub,hVc⟩:=qmp.mp hVp;have ⟨hw,h2p,hws⟩:=vk hpA (hVsub.trans (es _ _))
         rw[hVc,show s - 2+2=s by omega] at hw;exact mf.mpr ⟨mem_univ _,va p V,hw,⟨p,hpA,h2p⟩,hws.trans hz' ⟩
       · rcases cp.mp (by omega:0<#(tL A s z)) with ⟨p,hp⟩
         have ⟨hpA,V,hVp,_,hz' ⟩:p∈A∧∃ V∈A.powersetCard (s - 2),p∈V∧2*p+ ∑ x∈V,x=z:=by
          simpa only[tL,mf] using hp
         have ⟨hVsub,hVc⟩:=qmp.mp hVp;have ⟨hw,h2p,hws⟩:=vk hpA hVsub
         rw[hVc,show s - 2+2=s by omega] at hw;exact mf.mpr ⟨mem_univ _,va p V,hw,⟨p,hpA,h2p⟩,hws.trans hz' ⟩
      exact ⟨(#(pL A s z),#(tL A s z)),⟨vM hA hinj hs2 hsn (by omega),ha,hb⟩,hzK,rfl,rfl⟩
    · rintro ⟨p,⟨_,ha,hb⟩,_,h1,h2⟩;exact ⟨h1 ▸ ha,h2 ▸ hb⟩
   rw[hbs,card_biUnion]
   · rw[sum_filter];rfl
   · intro p1 _ p2 _ hne;exact dl.mpr fun z h1 h2=>hne (Prod.ext
      ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1)
      ((mf.mp h1).2.2.symm.trans (mf.mp h2).2.2))
  rw[l];have hl:∀ L:List (ℕ×ℕ),
   (L.map fun p=>(if a≤ p.1 && b≤ p.2 then (1:ℚ) else 0)*((zCount A s p.1 p.2:ℚ) / (mN n:ℚ))).sum=
   ((L.map fun p=>if a≤ p.1∧b≤ p.2 then zCount A s p.1 p.2 else 0).sum:ℚ) / (mN n:ℚ):=fun L=>by
   induction L with | nil=>simp | cons x tl ih=>
    simp only[qba,dq] at ih;simp only[qmc,qsc,qba,dq];rw[ih];split_ifs <;> push_cast <;> ring
  exact hl _
 have hbu:∀ (s:ℕ) (f:ℕ→ℕ→ℕ),
  (zL n s).foldl (fun acc p=>acc+(f p.1 p.2:ℚ)*V.Z s p.1 p.2) 0=
  (((zL n s).map fun p=>f p.1 p.2*zCount A s p.1 p.2).sum:ℚ) / (mN n:ℚ):=fun s f=>by
  rw[vB,za0];have hl:∀ L:List (ℕ×ℕ),
   (L.map fun p=>(f p.1 p.2:ℚ)*((zCount A s p.1 p.2:ℚ) / (mN n:ℚ))).sum=
   ((L.map fun p=>f p.1 p.2*zCount A s p.1 p.2).sum:ℚ) / (mN n:ℚ):=fun L=>by
   induction L with | nil=>simp | cons x tl ih=>simp only[qmc,qsc,ih,nca,Nat.cast_mul];ring
  exact hl _
 have hbv:vC V=(5*(#c5:ℚ)) / (d:ℚ):=by
  unfold vC;rw[hi (-1) 4 (by omega),hi 1 4 (by omega),hi 1 3 (by omega)];change _ - _+2*_+(tS A:ℚ) / (d:ℚ)=_
  have hq:(5*(#c5:ℚ))=(#(oP A (-1) 4):ℚ) - #(oP A 1 4)+2*#(oP A 1 3)+tS A:=by
   have h5:5*#c5=#(oP A (-1) 4) - #(oP A 1 4)+2*#(oP A 1 3)+tS A:=by
    simpa only[c5,nco] using h5c5
   have hB4:#(oP A 1 4)≤#(oP A (-1) 4):=by simpa only[nco] using hB4_V4
   have h:(5*#c5+#(oP A 1 4):ℕ)=#(oP A (-1) 4)+2*#(oP A 1 3)+tS A:=by omega
   have hq':((5*#c5+#(oP A 1 4):ℕ):ℚ)=((#(oP A (-1) 4)+2*#(oP A 1 3)+tS A:ℕ):ℚ):=by exact_mod_cast h
   push_cast at hq';linarith
  rw[hq];ring
 have hbz:vw V=(6*(#c6:ℚ)) / (d:ℚ):=by
  unfold vw;rw[hi (-1) 5 (by omega),hi 1 4 (by omega)]
  have hq:(6*(#c6:ℚ))=(#(oP A (-1) 5):ℚ)+2*#(oP A 1 4):=by exact_mod_cast h6c6
  rw[hq];ring
 have hca:vE V≤(4*(#c4:ℚ)) / (d:ℚ):=by
  unfold vE;rw[hi (-1) 3 (by omega),hi 1 3 (by omega),hi 1 2 (by omega)];change _ - _+2*_ - 2*((tS A:ℚ) / (d:ℚ))≤ _
  have hq:(#(oP A (-1) 3):ℚ) - #(oP A 1 3)+2*(#(oP A 1 2) - tS A)≤4*(#c4:ℚ):=by
   have h4:#(oP A (-1) 3) - #(oP A 1 3)+2*(#(oP A 1 2) - tS A)≤4*#c4:=by
    simpa only[c4,nco] using h4c4
   have hB3:#(oP A 1 3)≤#(oP A (-1) 3):=by simpa only[nco] using hB3_V3
   have h:(#(oP A (-1) 3)+2*#(oP A 1 2):ℕ)≤4*#c4+#(oP A 1 3)+2*tS A:=by omega
   have hq':((#(oP A (-1) 3)+2*#(oP A 1 2):ℕ):ℚ)≤((4*#c4+#(oP A 1 3)+2*tS A:ℕ):ℚ):=by exact_mod_cast h
   push_cast at hq';linarith
  have heq:(#(oP A (-1) 3):ℚ) / d - #(oP A 1 3) / d+2*(#(oP A 1 2) / d) - 2*(tS A / d)=
   ((#(oP A (-1) 3):ℚ) - #(oP A 1 3)+2*(#(oP A 1 2) - tS A)) / d:=by ring
  rw[heq];exact div_le_div_of_nonneg_right hq he.le
 have hcc:mF V:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro m j;refine ⟨by dsimp[V,mV];positivity,?_⟩
    dsimp[V,mV];rw[div_le_one (by positivity)]
    have:#(v3 A m j)≤#A.offDiag:=clc (fsu _ _)
    rw[← e] at this;exact_mod_cast this
  · refine ⟨by dsimp[V,mV];positivity,?_⟩;dsimp[V,mV];rw[div_le_one he];have hle1:tS A≤#(oP A 1 2):=hT_B2
    have hle2:2*#(oP A 1 2)=#(v3 A 1 2):=(wc hA hinj (by omega)).symm
    have hle3:#(v3 A 1 2)≤#A.offDiag:=clc (fsu _ _)
    have:tS A≤ d:=by rw[← e] at hle3;omega
    exact_mod_cast this
  · exact ⟨by dsimp[V,mV];exact Nat.cast_nonneg _,fun h14=>by dsimp[V,mV];exact_mod_cast hE12_14 h14⟩
  · intro m j t r;refine ⟨by dsimp[V,mV];exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) (by positivity),?_⟩
    dsimp[V,mV];rw[div_le_one (by positivity)]
    calc ∑ p∈v3 A m j,v6 A p t r
        ≤ ∑ p∈v3 A m j,(1:ℚ):=sum_le_sum fun p hp=>by
          have ⟨hodd,hm_e,_⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;by_cases hag:mT A p.1 p.2=-1∨mT A p.1 p.2=0
          · have hE3:=w5 hh hA hinj hbA haA hba hag
            calc v6 A p t r
                ≤ ∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1:=by
                  calc _≤ ∑ row∈(hX A p.1 p.2).filter (fun row=>#row.1=r∧eT p.1 p.2 row=t),(1:ℚ) / (4:ℚ)^#row.1:=
                          sum_le_sum fun row hrow=>by rw[(mf.mp hrow).2.1]
                    _≤ _:=sum_le_sum_of_subset_of_nonneg (fsu _ _) fun _ _ _ => by positivity
              _≤ ∑ row∈hX A p.1 p.2,(1:ℚ) / (Nat.choose (2*#row.1 - eT p.1 p.2 row - 2*(if mT A p.1 p.2=0 then 1 else 0)) (#row.1 - (if mT A p.1 p.2=0 then 1 else 0) - if eT p.1 p.2 row=2 then 1 else 0):ℚ):=
                  sum_le_sum fun row hrow=>by
                    set η:=if mT A p.1 p.2=0 then 1 else 0
                    set t':=eT p.1 p.2 row
                    set r':=#row.1
                    have hcf:2≤ r':=(mf.mp hrow).2
                    have hcg:2*r' - t' - 2*η≤2*r':=by omega
                    have hch:0< Nat.choose (2*r' - t' - 2*η) (r' - η - if t' =2 then 1 else 0):=
                      Nat.choose_pos (by dsimp[t'];unfold eT;split_ifs <;> omega)
                    have hci:Nat.choose (2*r' - t' - 2*η) (r' - η - if t' =2 then 1 else 0)≤4^r':=by
                      calc _≤2^(2*r' - t' - 2*η):=Nat.choose_le_two_pow _ _
                        _≤2^(2*r'):=Nat.pow_le_pow_right (by omega) hcg
                        _ = 4^r':=by rw[show (4:ℕ)=2^2 by norm_num,← pow_mul]
                    exact one_div_le_one_div_of_le (by exact_mod_cast hch) (by exact_mod_cast hci)
              _≤1:=hE3
          ·
            have ham:(mE A p.1 p.2).Nonempty:=by
              have hcm:=pair_class_mem hA hinj hM hno4 hd6 hbA haA hba
              have hak:mT A p.1 p.2=1∨mT A p.1 p.2=2:=by
                simp only[vc,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hcm
                push Not at hag
                rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
                  first | exact oL h.1 | exact oR h.1 | exact absurd h.1 hag.1 | exact absurd h.1 hag.2
              unfold mT at hak;by_contra hno;rw[dif_neg hno] at hak;omega
            have hcj:((hX A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=t)=∅:=by
              refine filter_eq_empty_iff.mpr fun row hrow _ => ?_;have ⟨hfe,hcf⟩:=mf.mp hrow
              let r0:=Classical.choose ham
              have han:=(mf.mp (ccs ham)).1;have hao:=(mf.mp (ccs ham)).2
              have hap:1≤ eT p.1 p.2 r0:=by
                have hak:mT A p.1 p.2=1∨mT A p.1 p.2=2:=by
                  have hcm:=pair_class_mem hA hinj hM hno4 hd6 hbA haA hba;simp only[vc,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hcm
                  push Not at hag
                  rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
                    first | exact oL h.1 | exact oR h.1 | exact absurd h.1 hag.1 | exact absurd h.1 hag.2
                unfold mT at hak;rw[dif_pos ham] at hak;rcases hak with h1 | h2
                · have:(eT p.1 p.2 r0:ℤ)=1:=h1;omega
                · have:(eT p.1 p.2 r0:ℤ)=2:=h2;omega
              have haq:=(mf.mp han).2.2.2.1
              have har:r0≠ row:=fun h=>by
                have h1:#row.1=1:=by simpa[r0,h] using hao
                omega
              have ⟨hc1,hc2⟩:=(v7 hA hinj hbA haA hba).2.1 r0 han row hfe har;rcases ce1.mp hao with ⟨x0,hx0⟩;rcases ce1.mp (haq.symm.trans hao) with ⟨y0,hy0⟩;rcases hc1 with ⟨z1,hz1⟩;rcases hc2 with ⟨z2,hz2⟩
              have has:x0∈row.2:=by have:=mem_inter.mp hz1;rw[hx0,ms] at this;exact this.1 ▸ this.2
              have hat:y0∈row.1:=by have:=mem_inter.mp hz2;rw[hy0,ms] at this;exact this.2 ▸ this.1
              have ⟨hb_nQ,ha_nP⟩:=vg hA hbA haA hba hfe;unfold eT at hap;rw[hx0,hy0] at hap;by_cases hbx:p.1=x0
              · exact hb_nQ (hbx ▸ has)
              · by_cases hay:p.2=y0
                · exact ha_nP (hay ▸ hat)
                · simp[hbx,hay] at hap
            unfold v6;rw[hcj,sum_empty];norm_num
      _ = (#(v3 A m j):ℚ):=by simp
      _≤(2*(d:ℚ)):=by
          have:=clc (fsu _ A.offDiag:v3 A m j⊆A.offDiag)
          rw[← e] at this;exact_mod_cast this
  · exact ⟨by dsimp[V,mV];positivity,by dsimp[V,mV,mN];exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_sub_one_of_lt hM) (by positivity)⟩
  · intro s;refine ⟨by dsimp[V,mV];positivity,?_⟩
    dsimp[V,mV,mN];rw[div_le_one (by positivity)]
    have h1:#(lK A s)≤ M:=by
     calc #(lK A s)≤#(univ:Finset (ZMod M)):=card_le_univ _
       _ = M:=by simp
    exact_mod_cast (by omega:#(lK A s)≤2^n)
  · intro s x y;dsimp[V,mV];positivity
  · intro s x;dsimp[V,mV];positivity
  · intro k;refine ⟨by dsimp[V,mV];exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)),?_⟩;dsimp[V,mV]
    have hck:(0:ℚ)≤(n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ):=by positivity
    by_cases hdw:(n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)=0
    · rw[hdw,div_zero];norm_num
    · rw[div_le_one (lt_of_le_of_ne hck (Ne.symm hdw))]
      have hle:v9 A k≤#A.offDiag*Nat.choose (n - 2) (k - 1):=by
       unfold v9
       calc A.offDiag.sum _≤ A.offDiag.sum fun _ => Nat.choose (n - 2) (k - 1):=
             sum_le_sum fun ⟨b,a⟩ hp=>by
               have ⟨hbA,haA,hba⟩:=mo.mp hp
               have hEc:#((A.erase b).erase a)=n - 2:=by
                 rw[cem (me.mpr ⟨hba.symm,haA⟩),cem hbA];omega
               calc _≤#(((A.erase b).erase a).powersetCard (k - 1)):=clc (fsu _ _)
                 _ = Nat.choose (n - 2) (k - 1):=by rw[card_powersetCard,hEc]
         _ = #A.offDiag*Nat.choose (n - 2) (k - 1):=by rw[sct,smul_eq_mul]
      have o:#A.offDiag=n*(n - 1):=by
       rw[offDiag_card,Nat.mul_sub_one]
      rw[o] at hle;exact_mod_cast hle
  · intro s hsa hsb x hx
    have hs2:2≤ s:=by dsimp only[vq,V,mV] at hsa;omega
    have hsn:s≤ n:=by dsimp only[vr,V,mV] at hsb;omega
    have hv:=wF hA hinj hs2 hsn hx;have haz:(zL n s).foldl (fun acc p=>
     if p.1== x then acc+((n - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0):Nat):ℚ)*V.Z s p.1 p.2 else acc) 0=
     (((zL n s).map fun p=>if p.1=x then (n - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0))*zCount A s p.1 p.2 else 0).sum:ℚ) / (mN n:ℚ):=by
     rw[vt,za0];have hl:∀ L:List (ℕ×ℕ),
      (L.map fun p=>if p.1== x then ((n - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0):Nat):ℚ)*((zCount A s p.1 p.2:ℚ) / (mN n:ℚ)) else 0).sum=
      ((L.map fun p=>if p.1=x then (n - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0))*zCount A s p.1 p.2 else 0).sum:ℚ) / (mN n:ℚ):=fun L=>by
      induction L with | nil=>simp | cons a tl ih=>
       simp only[beq_iff_eq] at ih;simp only[qmc,qsc,beq_iff_eq];rw[ih];by_cases hax:a.1=x <;> simp only[hax,itt,itf] <;> push_cast <;> ring
     exact hl _
    rw[show V.n=n from rfl,haz]
    have hL:(n:ℚ)*V.v s x=(vl A s x:ℚ) / (mN n:ℚ):=by dsimp[V,mV];rw[show (#A:ℚ)=(n:ℚ) from rfl,show (mN #A:ℚ)=(mN n:ℚ) from rfl];field_simp[hf.ne',hg.ne']
    rw[hL];exact div_le_div_of_nonneg_right (by exact_mod_cast hv) hg.le
  · intro tid a1 a2 hvr
    have hcp:=hvr;simp only[vy,qba,dq,beq_iff_eq] at hvr;rcases hvr with ⟨⟨_,hdom⟩,_⟩;have hcq:V.n=n:=rfl;have hc56:5*#c5+6*#c6≤ n:=hE11_c56;have hcr:∀ (s a:ℕ),
     (zL n s).foldl (fun acc p=>acc+(if a≤ p.1 then (1:ℚ) else 0)*V.Z s p.1 p.2) 0=
     (zL n s).foldl (fun acc p=>acc+(if a≤ p.1 && 0≤ p.2 then (1:ℚ) else 0)*V.Z s p.1 p.2) 0:=fun s a=>by
     congr 1;funext acc p;simp
    have hlist_le:=@vY
    match tid with
    | 0=>
     have h10:n=10:=by simpa only[hcq,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ v4 0=true)];dsimp only[v2];simp only[hcq]
     rw[hbr 5 3 1 (by omega) (by omega) (by omega)];have hle:=(hS95.1 h10).2.1;change (10:ℚ) / (mN n:ℚ)*(#c6:ℚ) - _≤0
     rw[sub_nonpos];rw[show (10:ℚ) / (mN n:ℚ)*(#c6:ℚ)=((10*#c6:ℕ):ℚ) / (mN n:ℚ) by push_cast;ring]
     exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hg.le
    | 1=>
     have h10:n=10:=by simpa only[hcq,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ v4 1=true)];dsimp only[v2];simp only[hcq]
     rw[hcr 5 4,hbr 5 4 0 (by omega) (by omega) (by omega)];have hle:=(hS95.1 h10).1;change (4:ℚ) / (mN n:ℚ)*(#c6:ℚ) - _≤0
     rw[sub_nonpos];rw[show (4:ℚ) / (mN n:ℚ)*(#c6:ℚ)=((4*#c6:ℕ):ℚ) / (mN n:ℚ) by push_cast;ring]
     exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hg.le
    | 2=>
     have h10:n=10:=by simpa only[hcq,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ v4 2=true)];dsimp only[v2];simp only[hcq]
     rw[hcr 6 4,hbr 6 4 0 (by omega) (by omega) (by omega)];have hle:=(hS95.1 h10).2.2;change (8:ℚ) / (mN n:ℚ)*(#c6:ℚ) - _≤0
     rw[sub_nonpos];rw[show (8:ℚ) / (mN n:ℚ)*(#c6:ℚ)=((8*#c6:ℕ):ℚ) / (mN n:ℚ) by push_cast;ring]
     exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hg.le
    | 3=>
     have h12:n=12:=by simpa only[hcq,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ v4 3=true)];dsimp only[v2];simp only[hcq]
     rw[hcr 6 4,hbr 6 4 0 (by omega) (by omega) (by omega),hi 1 4 (by omega)];have hle:=hS95.2 h12;change (36:ℚ) / (mN n:ℚ)*(#c6:ℚ) - (10*(d:ℚ)) / (mN n:ℚ)*((#(oP A 1 4):ℚ) / (d:ℚ)) - _≤0;have hrw:(36:ℚ) / (mN n:ℚ)*(#c6:ℚ) - (10*(d:ℚ)) / (mN n:ℚ)*((#(oP A 1 4):ℚ) / (d:ℚ))=
      ((36*#c6:ℕ):ℚ) / (mN n:ℚ) - ((10*#(oP A 1 4):ℕ):ℚ) / (mN n:ℚ):=by push_cast;field_simp[he.ne',hg.ne']
     rw[hrw,sub_nonpos,sub_le_iff_le_add,← add_div]
     exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hg.le
    | 4=>simp at hdom
    | 5=>
     have h13:n≤13:=by simpa only[hcq,dq] using hdom
     rw[if_neg (by decide:¬ v4 5=true)];dsimp only[v2];simp only[hcq,hbv,hbz]
     have hc:#c5+#c6≤ n / 5:=by omega
     have h1:((d:ℚ) / 5)*(5*(#c5:ℚ) / d)+((d:ℚ) / 6)*(6*(#c6:ℚ) / d)=(#c5:ℚ)+(#c6:ℚ):=by
      have hcv:=he.ne'
      calc ((d:ℚ) / 5)*(5*(#c5:ℚ) / d)+((d:ℚ) / 6)*(6*(#c6:ℚ) / d)
          =(#c5:ℚ)*((d:ℚ) / d)+(#c6:ℚ)*((d:ℚ) / d):=by ring
        _ = (#c5:ℚ)+(#c6:ℚ):=by rw[div_self hcv];ring
     rw[h1];exact sub_nonpos.mpr (by exact_mod_cast hc)
    | 6=>
     rw[if_neg (by decide:¬ v4 6=true)];dsimp only[v2];simp only[hcq,hbv]
     exact sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast (by omega:5*#c5≤5*(n / 5))) he.le)
    | 7=>
     rw[if_neg (by decide:¬ v4 7=true)];dsimp only[v2];simp only[hcq,hbz]
     exact sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast (by omega:6*#c6≤6*(n / 6))) he.le)
    | 8=>
     rw[if_neg (by decide:¬ v4 8=true)];dsimp only[v2];simp only[hcq]
     rw[hi (-1) 3 (by omega),hi 1 3 (by omega),hi (-1) 4 (by omega),
      hi 1 4 (by omega),hi (-1) 5 (by omega),hi (-1) 2 (by omega),hi 1 2 (by omega)]
     have hq:((3*(#(oP A (-1) 3)+#(oP A 1 3)+#(oP A (-1) 4)+#(oP A 1 4)+#(oP A (-1) 5))+
      (#(oP A (-1) 2)+#(oP A 1 2)):ℕ):ℚ)≤((3*n:ℕ):ℚ):=by exact_mod_cast hE11_pairs
     push_cast at hq
     have:∀ (x:ℚ),x=(#(oP A (-1) 3) / (d:ℚ)+#(oP A 1 3) / d+#(oP A (-1) 4) / d+#(oP A 1 4) / d+#(oP A (-1) 5) / d+1 / 3*(#(oP A (-1) 2) / d+#(oP A 1 2) / d) - (n:ℚ) / d)→ x≤0:=fun x hx=>by
      rw[hx];have hrw:#(oP A (-1) 3) / (d:ℚ)+#(oP A 1 3) / d+#(oP A (-1) 4) / d+#(oP A 1 4) / d+#(oP A (-1) 5) / d+1 / 3*(#(oP A (-1) 2) / d+#(oP A 1 2) / d) - (n:ℚ) / d=
       (3*(#(oP A (-1) 3)+#(oP A 1 3)+#(oP A (-1) 4)+#(oP A 1 4)+#(oP A (-1) 5))+(#(oP A (-1) 2)+#(oP A 1 2)) - 3*n) / (3*d):=by ring
      rw[hrw];exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
     exact this _ rfl
    | 9=>
     have ⟨h10,h12⟩:10≤ n∧n≤12:=by simpa only[hcq,qba,dq] using hdom
     rw[if_neg (by decide:¬ v4 9=true)];dsimp only[v2];simp only[hcq,hi 1 4 (by omega)];change ((12 - n:ℕ):ℚ)*(#c6:ℚ) - (d:ℚ)*((#(oP A 1 4):ℚ) / (d:ℚ))≤0;rw[mul_div_cancel₀ _ he.ne',sub_nonpos];exact_mod_cast hE12_1012 h10 h12
    | 10=>
     have h10:n=10:=by simpa only[hcq,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ v4 10=true)];dsimp only[v2];simp only[hcq]
     have h1:(d:ℚ)*vE V≤4*(#c4:ℚ):=by
      have:=mul_le_mul_of_nonneg_left hca he.le;rwa [mul_div_cancel₀ _ he.ne'] at this
     have h2:(8:ℚ)*(#c6:ℚ)+4*(#c4:ℚ)≤8:=by exact_mod_cast hE12_10_4 h10
     change (8:ℚ)*(#c6:ℚ)+(d:ℚ)*vE V - 8≤0;linarith
    | 11=>
     have h10:n=10:=by simpa only[hcq,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ v4 11=true)];dsimp only[v2];simp only[hcq,hi (-1) 2 (by omega)];change (d:ℚ)*((#(oP A (-1) 2):ℚ) / (d:ℚ))+27*(#c6:ℚ) - 30≤0;rw[mul_div_cancel₀ _ he.ne']
     have:(#(oP A (-1) 2):ℚ)+27*(#c6:ℚ)≤30:=by exact_mod_cast hE12_10_V2 h10
     linarith
    | 12=>
     have h12:n≤12:=by simpa only[hcq,dq] using hdom
     rw[if_neg (by decide:¬ v4 12=true)];dsimp only[v2];simp only[hcq,hbv];change ((n / 5:ℕ):ℚ)*(#c6:ℚ)+((d:ℚ) / 5)*(5*(#c5:ℚ) / d) - ((n / 5:ℕ):ℚ)≤0
     rw[show ((d:ℚ) / 5)*(5*(#c5:ℚ) / d)=(#c5:ℚ)*((d:ℚ) / d) by ring,div_self he.ne',mul_one]
     have:((n / 5:ℕ):ℚ)*(#c6:ℚ)+(#c5:ℚ)≤((n / 5:ℕ):ℚ):=by exact_mod_cast hE12_12 h12
     linarith
    | 13=>
     have h14:n≤14:=by simpa only[hcq,dq] using hdom
     rw[if_neg (by decide:¬ v4 13=true)];dsimp only[v2];simp only[hcq]
     change (#c6:ℚ) - 1≤0;linarith [show (#c6:ℚ)≤1 by exact_mod_cast hE12_14 h14]
    | 14=>
     have h7:n≤7:=by simpa only[hcq,dq] using hdom
     rw[if_neg (by decide:¬ v4 14=true)];dsimp only[v2];simp only[hcq,hi (-1) 4 (by omega),hi 1 4 (by omega),hi 1 3 (by omega)];change 3*((#(oP A (-1) 4):ℚ) / d - #(oP A 1 4) / d) - 2*((tS A:ℚ) / d)+#(oP A 1 3) / d≤0
     have hcx:3*(#(oP A (-1) 4):ℚ) - 3*#(oP A 1 4)+#(oP A 1 3) - 2*tS A=0:=by
      have h:=hE12_7 h7
      have hB4:#(oP A 1 4)≤#(oP A (-1) 4):=by simpa only[nco] using hB4_V4
      have hq:((3*(#(oP A (-1) 4) - #(oP A 1 4))+#(oP A 1 3):ℕ):ℚ)=((2*tS A:ℕ):ℚ):=by exact_mod_cast h
      push_cast[Nat.cast_sub hB4] at hq;linarith
     have:3*((#(oP A (-1) 4):ℚ) / d - #(oP A 1 4) / d) - 2*((tS A:ℚ) / d)+#(oP A 1 3) / d=
      (3*#(oP A (-1) 4) - 3*#(oP A 1 4)+#(oP A 1 3) - 2*tS A) / d:=by ring
     rw[this,hcx,zero_div]
    | 15=>
     have h9:n≤9:=by simpa only[hcq,dq] using hdom
     rw[if_neg (by decide:¬ v4 15=true)];dsimp only[v2];simp only[hcq]
     have hcy:#c6=0:=by simpa only[c6] using hE12_9 h9
     change (#c6:ℚ)≤0;rw[hcy];norm_num
    | 16=>
     rw[if_pos (by decide:v4 16=true)];dsimp only[v2];simp only[hcq];change vc.foldl (fun acc c=>acc+V.p c.1 c.2) 0 - 1=0;rw[vB,za0]
     have hnd:vc.Nodup:=by decide
     have htot:#A.offDiag=(vc.map fun c=>#(v3 A c.1 c.2)).sum:=by
      rw[← List.sum_toFinset _ hnd,← card_biUnion]
      · congr 1;ext ⟨b,a⟩
        simp only[mem_biUnion,List.mem_toFinset,v3,mf];exact ⟨fun hodd=>⟨(mT A b a,pJ A b a),
         by have ⟨hbA,haA,hba⟩:=mo.mp hodd;simpa[vc] using pair_class_mem hA hinj hM hno4 hd6 hbA haA hba,
         hodd,rfl,rfl⟩,fun ⟨_,_,hodd,_⟩=>hodd⟩
      · intro c1 _ c2 _ hne;exact dl.mpr fun p h1 h2=>hne (Prod.ext
         ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1)
         ((mf.mp h1).2.2.symm.trans (mf.mp h2).2.2))
     have hl:∀ L:List (ℤ×ℤ),(L.map fun c=>V.p c.1 c.2).sum=((L.map fun c=>#(v3 A c.1 c.2)).sum:ℚ) / (2*(d:ℚ)):=fun L=>by
      induction L with | nil=>simp | cons a tl ih=>simp only[qmc,qsc,ih,nca];dsimp[V,mV];ring
     rw[hl,← htot,← e];push_cast;field_simp[he.ne'];ring
    | 17=>
     rw[if_pos (by decide:v4 17=true)];dsimp only[v2];simp only[hcq];change vc.foldl (fun acc c=>acc+(c.2.natAbs:ℚ)*V.p c.1 c.2) 0 - 2*(V.p 0 0+V.p 0 1)=0;rw[vB,za0];have hE2b:=wx hA hinj
     have hnd:vc.Nodup:=by decide
     have hdb: ∑ p∈A.offDiag,(pJ A p.1 p.2).natAbs=
      (vc.map fun c=>c.2.natAbs*#(v3 A c.1 c.2)).sum:=by
      rw[← List.sum_toFinset _ hnd];have hai:(vc.toFinset:Set (ℤ×ℤ)).PairwiseDisjoint (fun c=>v3 A c.1 c.2):=fun c1 _ c2 _ hne=>
       dl.mpr fun p h1 h2=>hne (Prod.ext
        ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1)
        ((mf.mp h1).2.2.symm.trans (mf.mp h2).2.2))
      have hU:vc.toFinset.biUnion (fun c=>v3 A c.1 c.2)=A.offDiag:=by
       ext ⟨b,a⟩;simp only[mem_biUnion,List.mem_toFinset,v3,mf];exact ⟨fun ⟨_,_,h,_⟩=>h,fun hodd=>⟨(mT A b a,pJ A b a),
        by have ⟨hbA,haA,hba⟩:=mo.mp hodd;simpa[vc] using pair_class_mem hA hinj hM hno4 hd6 hbA haA hba,hodd,rfl,rfl⟩⟩
      rw[← hU,sum_biUnion hai]
      refine sum_congr rfl fun c _ => by
       calc ∑ p∈v3 A c.1 c.2,(pJ A p.1 p.2).natAbs= ∑ _p∈v3 A c.1 c.2,c.2.natAbs:=
             sum_congr rfl fun p hp=>by rw[(mf.mp hp).2.2]
         _ = c.2.natAbs*#(v3 A c.1 c.2):=by rw[sct,smul_eq_mul,mul_comm]
     have hdc:#(A.offDiag.filter fun p=>mT A p.1 p.2=0)=#(v3 A 0 0)+#(v3 A 0 1):=by
      have hd01:Disjoint (v3 A 0 0) (v3 A 0 1):=dl.mpr fun p h1 h2=>by
       have:=(mf.mp h1).2.2;have:=(mf.mp h2).2.2;omega
      rw[← cud hd01];congr 1;ext ⟨b,a⟩;simp only[v3,mu,mf]
      constructor
      · rintro ⟨hodd,hm0⟩;have ⟨hbA,haA,hba⟩:=mo.mp hodd
        have hcm:=pair_class_mem hA hinj hM hno4 hd6 hbA haA hba;simp only[hm0,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hcm;rcases hcm with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;>
         first | exact oL ⟨hodd,hm0,h⟩ | exact oR ⟨hodd,hm0,h⟩ | omega
      · rintro (⟨h,hm,_⟩ | ⟨h,hm,_⟩) <;> exact ⟨h,hm⟩
     have hl:∀ L:List (ℤ×ℤ),(L.map fun c=>(c.2.natAbs:ℚ)*V.p c.1 c.2).sum=
      ((L.map fun c=>c.2.natAbs*#(v3 A c.1 c.2)).sum:ℚ) / (2*(d:ℚ)):=fun L=>by
      induction L with | nil=>simp | cons a tl ih=>simp only[qmc,qsc,ih,nca,Nat.cast_mul];dsimp[V,mV];ring
     rw[hl,← hdb,hE2b,hdc];dsimp[V,mV];push_cast;ring
    | 18=>
     rw[if_neg (by decide:¬ v4 18=true)];dsimp only[v2];simp only[hcq];have hE2c:=wj hA hinj
     have heq:#(v3 A 2 (-2))+#(v3 A 2 0)=#(A.offDiag.filter fun p=>mT A p.1 p.2=2):=by
      have hd':Disjoint (v3 A 2 (-2)) (v3 A 2 0):=dl.mpr fun p h1 h2=>by
       have:=(mf.mp h1).2.2;have:=(mf.mp h2).2.2;omega
      rw[← cud hd'];congr 1;ext ⟨b,a⟩;simp only[v3,mu,mf]
      constructor
      · rintro (⟨h,hm,_⟩ | ⟨h,hm,_⟩) <;> exact ⟨h,hm⟩
      · rintro ⟨hodd,hm2⟩;have ⟨hbA,haA,hba⟩:=mo.mp hodd
        have hcm:=pair_class_mem hA hinj hM hno4 hd6 hbA haA hba;simp only[hm2,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hcm;rcases hcm with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;>
         first | exact oL ⟨hodd,hm2,h⟩ | exact oR ⟨hodd,hm2,h⟩ | omega
     have hq:(#(v3 A 2 (-2)):ℚ)+#(v3 A 2 0)≤2:=by exact_mod_cast (heq ▸ hE2c)
     change (d:ℚ)*(#(v3 A 2 (-2)) / (2*d)+#(v3 A 2 0) / (2*d)) - 1≤0
     have:(d:ℚ)*(#(v3 A 2 (-2)) / (2*d)+#(v3 A 2 0) / (2*d))=(#(v3 A 2 (-2))+#(v3 A 2 0)) / 2:=by
      have hcv:(d:ℚ)≠0:=he.ne'
      calc (d:ℚ)*(#(v3 A 2 (-2)) / (2*d)+#(v3 A 2 0) / (2*d))
          =(d:ℚ)*((#(v3 A 2 (-2))+#(v3 A 2 0)) / (2*d)):=by ring
        _ = (#(v3 A 2 (-2))+#(v3 A 2 0)) / 2:=by rw[show (2:ℚ)*d=d*2 by ring,mul_div_assoc',mul_div_mul_left _ _ hcv]
     rw[this];linarith
    | 19=>
     have hag:a1=-1∨a1=0:=by
      have hd':((a1== -1 || a1== 0) && vp.contains (a1,a2))=true:=hdom;simpa[qbot,beq_iff_eq] using (qba _ _ |>.mp hd').1
     rw[if_neg (by decide:¬ v4 19=true)];dsimp only[v2];simp only[hcq];have haz:∀ (ts:List Nat) (init:ℚ),
      ts.foldl (fun acc t=>(List.range (n / 2+1)).foldl (fun a r=>
       if v5 n a1 a2 t r then a+((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*(if a1== 0 then 1 else 0)) (r - (if a1== 0 then 1 else 0) - if t== 2 then 1 else 0):ℚ)*V.x a1 a2 t r else a) acc) init=
      init+(ts.map fun t=>((List.range (n / 2+1)).map fun r=>
       if v5 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*(if a1== 0 then 1 else 0)) (r - (if a1== 0 then 1 else 0) - if t== 2 then 1 else 0):ℚ)*V.x a1 a2 t r else 0).sum).sum:=by
      intro ts;induction ts with
      | nil=>intro init;simp
      | cons t tl ih=>intro init;simp only[List.foldl_cons,qmc,qsc];rw[vt,ih];ring
     rw[haz,za0]
     set ηI:ℤ:=if a1== 0 then 1 else 0
     set ηN:ℕ:=if a1=0 then 1 else 0
     have hsum_le:(([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
      if v5 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*V.x a1 a2 t r else 0).sum).sum≤
      (∑ p∈v3 A a1 a2,(1:ℚ)) / (2*(d:ℚ)):=by
      have hbb:∀ p∈v3 A a1 a2,
       (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
        if v5 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*v6 A p t r else 0).sum).sum≤1:=fun p hp=>by
       have ⟨hodd,hm_e,hj_e⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have hE3:=w5 hh hA hinj hbA haA hba (hm_e ▸ hag)
       let g (t r:ℕ):ℚ:= ∑ row∈(hX A p.1 p.2).filter (fun row=>#row.1=r∧eT p.1 p.2 row=t),
        (1:ℚ) / (Nat.choose (2*#row.1 - eT p.1 p.2 row - 2*ηN) (#row.1 - ηN - if eT p.1 p.2 row=2 then 1 else 0):ℚ)
       have hdg:∀ t∈([0,1,2]:List Nat),∀ r∈List.range (n / 2+1),
        (if v5 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*v6 A p t r else 0)=g t r:=fun t ht_m r _ => by
        have ht2:t≤2:=by simp at ht_m;omega
        by_cases hv:v5 n a1 a2 t r=true
        · simp only[hv,itt];unfold v6;dsimp only[g];rw[mul_sum];refine sum_congr rfl fun row hrow=>?_;have ⟨_,hrc,htc⟩:=mf.mp hrow;rw[hrc,htc]
          have hcf:2≤ r:=by simp[v5,qba,dq] at hv;omega
          have hcg:2*(r:ℤ) - t - 2*ηI=((2*r - t - 2*ηN:ℕ):ℤ):=by dsimp[ηI,ηN];by_cases h0:a1=0 <;> simp[h0] <;> omega
          have hbot:(r:ℤ) - ηI - (if (t== 2)=true then 1 else 0)=((r - ηN - if t=2 then 1 else 0:ℕ):ℤ):=by
           dsimp[ηI,ηN];by_cases h0:a1=0 <;> by_cases h2:t=2 <;> simp[h0,h2] <;> omega
          rw[hcg,hbot];unfold iComb
          simp only[show ¬(((2*r - t - 2*ηN:ℕ):ℤ)<0) by omega,
           show ¬(((r - ηN - if t=2 then 1 else 0:ℕ):ℤ)<0) by omega,
           show ¬(((r - ηN - if t=2 then 1 else 0:ℕ):ℤ)>((2*r - t - 2*ηN:ℕ):ℤ)) by dsimp[ηN];split_ifs <;> omega,
           Bool.or_self,bft,itf,decide_false,Int.toNat_natCast]
          have hp4:((2^(2*r):ℕ):ℚ)=(4:ℚ)^r:=by rw[show (4:ℚ)=2^2 by norm_num,← pow_mul];norm_cast
          rw[hp4];field_simp[pow_ne_zero r (by norm_num:(4:ℚ)≠0)]
        · simp only[hv,itf];symm;dsimp only[g];refine sum_eq_zero fun row hrow=>?_;have ⟨hhi',hrc,htc⟩:=mf.mp hrow;have hv':=vJ hA hinj hbA haA hba hhi' (hm_e ▸ hag);rw[hm_e,hj_e,htc,hrc] at hv';exact absurd hv' hv
       have hc:(([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
        if v5 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*v6 A p t r else 0).sum).sum=
        (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>g t r).sum).sum:=by
        congr 1;refine mcl fun t ht=>by congr 1;exact mcl fun r hr=>hdg t ht r hr
       rw[hc];have hto:(([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>g t r).sum).sum=
        ∑ x∈({0,1,2}:Finset ℕ)×ˢ Finset.range (n / 2+1),g x.1 x.2:=by
        rw[sum_product]
        have hl:∀ f':ℕ→ℚ,∑ r∈Finset.range (n / 2+1),f' r=((List.range (n / 2+1)).map f').sum:=fun f' =>by
         rw[← List.sum_toFinset _ List.nodup_range];congr 1;ext r;simp
        simp only[qmc,List.map_nil,qsc,List.sum_nil,add_zero,hl];norm_num
       rw[hto];dsimp only[g];rw[← sum_biUnion]
       · have hdl:(({0,1,2}:Finset ℕ)×ˢ Finset.range (n / 2+1)).biUnion
          (fun x=>(hX A p.1 p.2).filter fun row=>#row.1=x.2∧eT p.1 p.2 row=x.1)=hX A p.1 p.2:=by
          ext row;simp only[mem_biUnion,mem_product,mn,ms,mem_range,mf]
          constructor
          · rintro ⟨_,_,h,_,_⟩;exact h
          · intro hhi';have hv':=vJ hA hinj hbA haA hba hhi' (hm_e ▸ hag);simp only[v5,qba,dq] at hv'
            exact ⟨(eT p.1 p.2 row,#row.1),⟨by omega,by omega⟩,hhi',rfl,rfl⟩
         rw[hdl];simpa[ηN,hm_e] using hE3
       · intro x1 _ x2 _ hne;exact dl.mpr fun row h1 h2=>hne (Prod.ext
          ((mf.mp h1).2.2.symm.trans (mf.mp h2).2.2)
          ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1))
      have hbg:∀ (L:List ℕ) (f:ℕ→ℚ) (c:ℚ),(L.map fun x=>f x / c).sum=(L.map f).sum / c:=by
       intro L f c;induction L with | nil=>simp | cons a tl ih=>simp only[qmc,qsc,ih];ring
      have hbf:∀ (L:List ℕ) (f:ℕ→(ZMod M×ZMod M)→ℚ),
       (L.map fun x=> ∑ p∈v3 A a1 a2,f x p).sum= ∑ p∈v3 A a1 a2,(L.map fun x=>f x p).sum:=by
       intro L f;induction L with | nil=>simp | cons a tl ih=>simp only[qmc,qsc,ih,← sad]
      have hdm:∀ t r:ℕ,
       (if v5 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*V.x a1 a2 t r else 0)=
       (∑ p∈v3 A a1 a2,if v5 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*v6 A p t r else 0) / (2*(d:ℚ)):=fun t r=>by
       by_cases hv:v5 n a1 a2 t r=true
       · simp only[hv,itt];dsimp only[V,mV];rw[mul_div_assoc',mul_sum]
       · simp[hv]
      change (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
       if v5 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*V.x a1 a2 t r else 0).sum).sum≤ _
      have hdn:∀ t,((List.range (n / 2+1)).map fun r=>
       if v5 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*V.x a1 a2 t r else 0).sum=
       ((List.range (n / 2+1)).map fun r=>
        ∑ p∈v3 A a1 a2,if v5 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*v6 A p t r else 0).sum / (2*(d:ℚ)):=fun t=>by
       calc _ = ((List.range (n / 2+1)).map fun r=>(∑ p∈v3 A a1 a2,if v5 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*v6 A p t r else 0) / (2*(d:ℚ))).sum:=by
             congr 1;exact mcl fun r _ => hdm t r
         _ = _:=hbg _ _ _
      rw[show (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
       if v5 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*V.x a1 a2 t r else 0).sum).sum=
       (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
        ∑ p∈v3 A a1 a2,if v5 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*v6 A p t r else 0).sum / (2*(d:ℚ))).sum from
       congrArg List.sum (mcl fun t _ => hdn t),hbg [0,1,2] _ _]
      rw[show (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
       ∑ p∈v3 A a1 a2,if v5 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*v6 A p t r else 0).sum).sum=
       (([0,1,2]:List Nat).map fun t=> ∑ p∈v3 A a1 a2,((List.range (n / 2+1)).map fun r=>
        if v5 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*v6 A p t r else 0).sum).sum from
       congrArg List.sum (mcl fun t _ => hbf _ _),hbf]
      exact div_le_div_of_nonneg_right (sum_le_sum hbb) (by positivity)
     have hVp_eq:(∑ _p∈v3 A a1 a2,(1:ℚ)) / (2*(d:ℚ))=V.p a1 a2:=by
      change _ = (#(v3 A a1 a2):ℚ) / (2*(d:ℚ));rw[sct,nsmul_eq_mul,mul_one]
     linarith
    | 20=>
     have hdo:a1=0∨a1=1:=by simpa[qbot,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ v4 20=true)];dsimp only[v2,medB];simp only[hcq];rw[haw 0 a1 (oR rfl),hbp 0 a1 (oR rfl)];have hle: ∑ p∈v3 A 0 a1,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1≤
      (1 / 12 - (67 / 256:ℚ) / 4)* ∑ p∈v3 A 0 a1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)+
      ((67 / 256:ℚ) / 4)*#(v3 A 0 a1):=by
      rw[mul_sum,show ((67 / 256:ℚ) / 4)*#(v3 A 0 a1)= ∑ _p∈v3 A 0 a1,(67 / 256:ℚ) / 4 by rw[sct,nsmul_eq_mul];ring,← sad]
      refine sum_le_sum fun p hp=>by
       have ⟨hodd,hm0,hj⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;linarith [(vR hh hA hinj hbA haA hba hm0 (hj ▸ hdo)).2.2.1]
     have hd2:(0:ℚ)<2*(d:ℚ):=by positivity
     have hdq:=div_le_div_of_nonneg_right hle hd2.le;change _ - (1 / 12 - (67 / 256:ℚ) / 4)*_ - ((67 / 256:ℚ) / 4)*((#(v3 A 0 a1):ℚ) / (2*(d:ℚ)))≤0;rw[add_div,mul_div_assoc,mul_div_assoc] at hdq;linarith
    | 21=>
     have hdo:a1=0∨a1=1:=by simpa[qbot,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ v4 21=true)];dsimp only[v2,medB,vA];simp only[hcq];rw[haw 0 a1 (oR rfl),hbp 0 a1 (oR rfl),hbq 0 a1 (oR rfl)];have hle: ∑ p∈v3 A 0 a1,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1+
      ((3 / 512:ℚ) / 4)* ∑ p∈v3 A 0 a1,(#((hX A p.1 p.2).filter fun row=>#row.1=3):ℚ)≤
      (1 / 12 - (67 / 256:ℚ) / 4)* ∑ p∈v3 A 0 a1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)+
      ((67 / 256+3 / 512:ℚ) / 4)*#(v3 A 0 a1):=by
      simp_rw[mul_sum,show ((67 / 256+3 / 512:ℚ) / 4)*#(v3 A 0 a1)= ∑ _p∈v3 A 0 a1,(67 / 256+3 / 512:ℚ) / 4 by rw[sct,nsmul_eq_mul];ring,← sad]
      refine sum_le_sum fun p hp=>by
       have ⟨hodd,hm0,hj⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;linarith [(vR hh hA hinj hbA haA hba hm0 (hj ▸ hdo)).2.2.2]
     have hdq:=div_le_div_of_nonneg_right hle (by positivity:(0:ℚ)≤2*d)
     change _+((3 / 512:ℚ) / 4)*_ - (1 / 12 - (67 / 256:ℚ) / 4)*_ - ((67 / 256+3 / 512:ℚ) / 4)*((#(v3 A 0 a1):ℚ) / (2*(d:ℚ)))≤0;rw[add_div,add_div,mul_div_assoc,mul_div_assoc,mul_div_assoc] at hdq;linarith
    | 22=>
     have hdo:a1=0∨a1=1:=by simpa[qbot,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ v4 22=true)];dsimp only[v2];simp only[hcq];rw[hbp 0 a1 (oR rfl)]
     have hle: ∑ p∈v3 A 0 a1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)≤#(v3 A 0 a1):=by
      calc _≤ ∑ _p∈v3 A 0 a1,(1:ℚ):=sum_le_sum fun p hp=>by
            have ⟨hodd,hm0,hj⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;exact_mod_cast (vR hh hA hinj hbA haA hba hm0 (hj ▸ hdo)).1
        _ = _:=by rw[sct,nsmul_eq_mul,mul_one]
     exact sub_nonpos.mpr (div_le_div_of_nonneg_right hle (by positivity))
    | 23=>
     have hdo:a1=0∨a1=1:=by simpa[qbot,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ v4 23=true)];dsimp only[v2];simp only[hcq];rw[hbq 0 a1 (oR rfl),hbp 0 a1 (oR rfl)];have hle: ∑ p∈v3 A 0 a1,(#((hX A p.1 p.2).filter fun row=>#row.1=3):ℚ)+
      2* ∑ p∈v3 A 0 a1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)≤
      ((3 - a1:ℤ):ℚ)*#(v3 A 0 a1):=by
      rw[mul_sum,show ((3 - a1:ℤ):ℚ)*#(v3 A 0 a1)= ∑ _p∈v3 A 0 a1,((3 - a1:ℤ):ℚ) by rw[sct,nsmul_eq_mul];ring,← sad]
      refine sum_le_sum fun p hp=>by
       have ⟨hodd,hm0,hj⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have h:=(vR hh hA hinj hbA haA hba hm0 (hj ▸ hdo)).2.1
       rw[hj] at h;have hq:((3 - a1.toNat:ℕ):ℚ)=((3 - a1:ℤ):ℚ):=by rcases hdo with rfl | rfl <;> norm_num
       rw[← hq];exact_mod_cast h
     have hdq:=div_le_div_of_nonneg_right hle (by positivity:(0:ℚ)≤2*d)
     change _+2*_ - ((3 - a1:ℤ):ℚ)*((#(v3 A 0 a1):ℚ) / (2*(d:ℚ)))≤0;rw[add_div,mul_div_assoc,mul_div_assoc] at hdq;linarith
    | 24=>
     rw[if_neg (by decide:¬ v4 24=true)];dsimp only[v2,medB];simp only[hcq];rw[haw (-1) a1 (oL rfl)];have hle: ∑ p∈v3 A (-1) a1,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1≤
      (67 / 256:ℚ)*#(v3 A (-1) a1):=by
      calc _≤ ∑ _p∈v3 A (-1) a1,(67 / 256:ℚ):=sum_le_sum fun p hp=>by
            have ⟨hodd,_,_⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have hE5:=(vH hh (Finset.Subset.refl A) hA hinj
              (F:=hX A p.1 p.2) (δ:=2*(p.2 - p.1))
              (fun r hr=>let b_:=(v7 hA hinj hbA haA hba).1 r (fsu _ _ hr);⟨b_.1,b_.2.1,b_.2.2.1⟩)
              (fun r1 h1 r2 h2 hne=>(v7 hA hinj hbA haA hba).2.1 r1 (fsu _ _ h1) r2 (fsu _ _ h2) hne)
              (fun r hr=>((v7 hA hinj hbA haA hba).1 r (fsu _ _ hr)).2.2.2.1)
              (fun r hr=>⟨((v7 hA hinj hbA haA hba).1 r (fsu _ _ hr)).2.2.2.2.1,(mf.mp hr).2⟩)).2.1
            exact (le_of_eq (sum_congr rfl fun r hr=>by
              have hl:=((v7 hA hinj hbA haA hba).1 r (fsu _ _ hr)).2.2.2.2.1
              unfold z4;rw[← hl,show #r.1+#r.1=2*#r.1 by omega,pow_mul];norm_num)).trans hE5
        _ = _:=by rw[sct,nsmul_eq_mul];ring
     have hdq:=div_le_div_of_nonneg_right hle (by positivity:(0:ℚ)≤2*d)
     rw[mul_div_assoc] at hdq;change _ - (67 / 256:ℚ)*((#(v3 A (-1) a1):ℚ) / (2*(d:ℚ)))≤0;linarith
    | 25=>
     rw[if_neg (by decide:¬ v4 25=true)];dsimp only[v2,medB,vA];simp only[hcq];rw[haw (-1) a1 (oL rfl),hbp (-1) a1 (oL rfl)];have hle: ∑ p∈v3 A (-1) a1,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1+
      (3 / 512:ℚ)* ∑ p∈v3 A (-1) a1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)≤
      (67 / 256+3 / 512:ℚ)*#(v3 A (-1) a1):=by
      rw[mul_sum,← sad]
      calc _≤ ∑ _p∈v3 A (-1) a1,(67 / 256+3 / 512:ℚ):=sum_le_sum fun p hp=>by
            have ⟨hodd,_,_⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have hE5:=(vH hh (Finset.Subset.refl A) hA hinj
              (F:=hX A p.1 p.2) (δ:=2*(p.2 - p.1))
              (fun r hr=>let b_:=(v7 hA hinj hbA haA hba).1 r (fsu _ _ hr);⟨b_.1,b_.2.1,b_.2.2.1⟩)
              (fun r1 h1 r2 h2 hne=>(v7 hA hinj hbA haA hba).2.1 r1 (fsu _ _ h1) r2 (fsu _ _ h2) hne)
              (fun r hr=>((v7 hA hinj hbA haA hba).1 r (fsu _ _ hr)).2.2.2.1)
              (fun r hr=>⟨((v7 hA hinj hbA haA hba).1 r (fsu _ _ hr)).2.2.2.2.1,(mf.mp hr).2⟩)).2.2
            have hmr: ∑ r∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#r.1= ∑ r∈hX A p.1 p.2,z4 r:=
              sum_congr rfl fun r hr=>by
                have hl:=((v7 hA hinj hbA haA hba).1 r (fsu _ _ hr)).2.2.2.2.1
                unfold z4;rw[← hl,show #r.1+#r.1=2*#r.1 by omega,pow_mul];norm_num
            rw[hmr];exact hE5
        _ = _:=by rw[sct,nsmul_eq_mul];ring
     have hdq:=div_le_div_of_nonneg_right hle (by positivity:(0:ℚ)≤2*d)
     change _+(3 / 512:ℚ)*_ - (67 / 256+3 / 512:ℚ)*((#(v3 A (-1) a1):ℚ) / (2*(d:ℚ)))≤0;rw[add_div,mul_div_assoc,mul_div_assoc] at hdq;linarith
    | 26=>
     rw[if_neg (by decide:¬ v4 26=true)];dsimp only[v2];simp only[hcq];rw[hbp (-1) a1 (oL rfl)]
     have hle: ∑ p∈v3 A (-1) a1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)≤3*#(v3 A (-1) a1):=by
      calc _≤ ∑ _p∈v3 A (-1) a1,(3:ℚ):=sum_le_sum fun p hp=>by
            have ⟨hodd,_,_⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have hE5:=(vH hh (Finset.Subset.refl A) hA hinj
              (F:=hX A p.1 p.2) (δ:=2*(p.2 - p.1))
              (fun r hr=>let b_:=(v7 hA hinj hbA haA hba).1 r (fsu _ _ hr);⟨b_.1,b_.2.1,b_.2.2.1⟩)
              (fun r1 h1 r2 h2 hne=>(v7 hA hinj hbA haA hba).2.1 r1 (fsu _ _ h1) r2 (fsu _ _ h2) hne)
              (fun r hr=>((v7 hA hinj hbA haA hba).1 r (fsu _ _ hr)).2.2.2.1)
              (fun r hr=>⟨((v7 hA hinj hbA haA hba).1 r (fsu _ _ hr)).2.2.2.2.1,(mf.mp hr).2⟩)).1
            exact_mod_cast hE5
        _ = _:=by rw[sct,nsmul_eq_mul];ring
     have hdq:=div_le_div_of_nonneg_right hle (by positivity:(0:ℚ)≤2*d)
     rw[mul_div_assoc] at hdq;change _ - 3*((#(v3 A (-1) a1):ℚ) / (2*(d:ℚ)))≤0;linarith
    | 27 | 28 | 29 | 30 | 31=>
     exact wf hA hinj hlo hhi hFix uWin
      (by simpa only[nco] using hT_B2)
      (by simpa only[nco] using hB4_V4)
      (by simpa only[nco] using h2T_V4)
      (fun j hj2 hj4=>by simpa only[nco] using hE9_prop j hj2 hj4)
      hi ho hbi hbp (by omega) (by omega) a1 a2 hcp
    | 32 | 33 | 34 | 35=>
     exact wu hA hinj hlo hhi hFix uWin
      (by simpa only[nco] using hT_B2)
      (by simpa only[nco] using hB4_V4)
      (by simpa only[nco] using h2T_V4)
      (fun j hj2 hj4=>by simpa only[nco] using hE9_prop j hj2 hj4)
      hi ho hbi hbp (by omega) (by omega) a1 a2 hcp
    | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48=>
     exact wo hA hinj hlo hFix uWin e hCh hu hbu hbz (by omega) (by omega) a1 a2 hcp
    | tid+49=>simp at hdom
 exact hcc
end MED_SEC
set_option maxHeartbeats 1600000 in
theorem n7_T0_unsat (V:MedVars) (hn:V.n=7) (hf:V.hFix=2) (hu:V.uWin=5)
 (hF:mF V)
 (hT0:V.T=0):False:=by
 have a:zL 7 2=[(1,0)]:=by decide
 have b:zL 7 3=[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(5,0),(5,1),(5,2)]:=by decide
 have c:zL 7 4=[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3)]:=by decide
 have d:=hF.2.2.2.2.2.2.2.2.2.2 16 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 16=true)] at d
 have e:(2643:ℚ)*v2 V 16 (0) (0)≤0:=by rw[d];norm_num
 have f:=hF.2.2.2.2.2.2.2.2.2.2 17 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 17=true)] at f
 have g:(-784:ℚ)*v2 V 17 (0) (0)≤0:=by rw[f];norm_num
 have h:=hF.2.2.2.2.2.2.2.2.2.2 18 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 18=true)] at h
 have j:(30:ℚ)*v2 V 18 (0) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) h
 have k:=hF.2.2.2.2.2.2.2.2.2.2 26 (-2) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 26=true)] at k
 have l:(146:ℚ)*v2 V 26 (-2) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) k
 have m:=hF.2.2.2.2.2.2.2.2.2.2 26 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 26=true)] at m
 have o:(693:ℚ)*v2 V 26 (0) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) m
 have q:=hF.2.2.2.2.2.2.2.2.2.2 26 (1) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 26=true)] at q
 have r:(401:ℚ)*v2 V 26 (1) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) q
 have s:=hF.2.2.2.2.2.2.2.2.2.2 27 (1) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 27=true)] at s
 have t:(4667:ℚ)*v2 V 27 (1) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) s
 have u:=hF.2.2.2.2.2.2.2.2.2.2 26 (2) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 26=true)] at u
 have w:(146:ℚ)*v2 V 26 (2) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) u
 have y:=hF.2.2.2.2.2.2.2.2.2.2 30 (3) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 30=true)] at y
 have z:(146:ℚ)*v2 V 30 (3) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) y
 have ha:=hF.2.2.2.2.2.2.2.2.2.2 26 (4) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 26=true)] at ha
 have hb:(146:ℚ)*v2 V 26 (4) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) ha
 have hc:=hF.2.2.2.2.2.2.2.2.2.2 28 (4) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 28=true)] at hc
 have hd:(292:ℚ)*v2 V 28 (4) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) hc
 have he:=hF.2.2.2.2.2.2.2.2.2.2 26 (5) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 26=true)] at he
 have hg:(146:ℚ)*v2 V 26 (5) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) he
 have hh:=hF.2.2.2.2.2.2.2.2.2.2 22 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 22=true)] at hh
 have hi:(693:ℚ)*v2 V 22 (0) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) hh
 have hj:=hF.2.2.2.2.2.2.2.2.2.2 32 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 32=true)] at hj
 have hk:(73:ℚ)*v2 V 32 (0) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) hj
 have hl:=hF.2.2.2.2.2.2.2.2.2.2 34 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 34=true)] at hl
 have hm:(1015:ℚ)*v2 V 34 (0) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) hl
 have ho:=hF.2.2.2.2.2.2.2.2.2.2 35 (2) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 35=true)] at ho
 have hp:(10208:ℚ)*v2 V 35 (2) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) ho
 have hq:=hF.2.2.2.2.2.2.2.2.2.2 47 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 47=true)] at hq
 have hr:(490:ℚ)*v2 V 47 (0) (0)≤0:=by rw[hq];norm_num
 have ht:=hF.2.2.2.2.2.2.2.2.2.2 14 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 14=true)] at ht
 have hv:(1422:ℚ)*v2 V 14 (0) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) ht
 have hw:=hF.2.2.2.2.2.2.2.2.2.2 15 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 15=true)] at hw
 have hx:(490:ℚ)*v2 V 15 (0) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) hw
 have hy:=hF.2.2.2.2.2.2.2.2.2.2 36 (3) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 36=true)] at hy
 have hz:(6000:ℚ)*v2 V 36 (3) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) hy
 have haa:=hF.2.2.2.2.2.2.2.2.2.2 42 (2) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 42=true)] at haa
 have hab:(-30000:ℚ)*v2 V 42 (2) (0)≤0:=by rw[haa];norm_num
 have hac:=hF.2.2.2.2.2.2.2.2.2.2 38 (2) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 38=true)] at hac
 have had:(-30000:ℚ)*v2 V 38 (2) (0)≤0:=by rw[hac];norm_num
 have hae:=hF.2.2.2.2.2.2.2.2.2.2 39 (2) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 39=true)] at hae
 have haf:(-30000:ℚ)*v2 V 39 (2) (0)≤0:=by rw[hae];norm_num
 have hag:=hF.2.2.2.2.2.2.2.2.2.2 40 (2) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 40=true)] at hag
 have hah:(-30000:ℚ)*v2 V 40 (2) (0)≤0:=by rw[hag];norm_num
 have hai:=hF.2.2.2.2.2.2.2.2.2.2 37 (3) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 37=true)] at hai
 have haj:(6000:ℚ)*v2 V 37 (3) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) hai
 have hak:=hF.2.2.2.2.2.2.2.2.2.2 41 (3) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 41=true)] at hak
 have hal:(-6000:ℚ)*v2 V 41 (3) (0)≤0:=by rw[hak];norm_num
 have ham:=hF.2.2.2.2.2.2.2.2.2.2 42 (3) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 42=true)] at ham
 have han:(-6000:ℚ)*v2 V 42 (3) (0)≤0:=by rw[ham];norm_num
 have hao:=hF.2.2.2.2.2.2.2.2.2.2 38 (3) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 38=true)] at hao
 have hap:(6000:ℚ)*v2 V 38 (3) (0)≤0:=by rw[hao];norm_num
 have haq:=hF.2.2.2.2.2.2.2.2.2.2 39 (3) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 39=true)] at haq
 have har:(6000:ℚ)*v2 V 39 (3) (0)≤0:=by rw[haq];norm_num
 have has:=hF.2.2.2.2.2.2.2.2.2.2 40 (3) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 40=true)] at has
 have hat:(6000:ℚ)*v2 V 40 (3) (0)≤0:=by rw[has];norm_num
 have hau:=hF.2.2.2.2.2.2.2.2.2.2 37 (4) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 37=true)] at hau
 have hav:(6000:ℚ)*v2 V 37 (4) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) hau
 have haw:=hF.2.2.2.2.2.2.2.2.2.2 41 (4) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 41=true)] at haw
 have hax:(-5111:ℚ)*v2 V 41 (4) (0)≤0:=by rw[haw];norm_num
 have hay:=hF.2.2.2.2.2.2.2.2.2.2 42 (4) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 42=true)] at hay
 have haz:(-1778:ℚ)*v2 V 42 (4) (0)≤0:=by rw[hay];norm_num
 have hba:=hF.2.2.2.2.2.2.2.2.2.2 38 (4) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 38=true)] at hba
 have hbb:(4222:ℚ)*v2 V 38 (4) (0)≤0:=by rw[hba];norm_num
 have hbc:=hF.2.2.2.2.2.2.2.2.2.2 39 (4) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 39=true)] at hbc
 have hbd:(889:ℚ)*v2 V 39 (4) (0)≤0:=by rw[hbc];norm_num
 have hbe:=hF.2.2.2.2.2.2.2.2.2.2 40 (4) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 40=true)] at hbe
 have hbf:(889:ℚ)*v2 V 40 (4) (0)≤0:=by rw[hbe];norm_num
 have hbg:(1452:ℚ)*V.T≤0:=by rw[hT0];norm_num
 have hbh:(3000:ℚ)*((7:ℚ)*V.v 3 3 - (zL 7 3).foldl (fun acc p=>if p.1== 3 then acc+((7 - 1 - 3 - (if 2≤3+p.2 then 1 else 0):Nat):ℚ)*V.Z 3 p.1 p.2 else acc) 0)≤0:=by
  have hvb:=hF.2.2.2.2.2.2.2.2.2.1 3 (by rw[hn,hu];decide) (by rw[hn];decide) 3 (by rw[hn];decide)
  rw[hn] at hvb;have hs1:(3 - 2:ℕ)=1:=rfl;rw[hs1] at hvb;push_cast at hvb;linarith
 have hbk:(2643:ℚ)*v2 V 16 (0) (0)+(-784:ℚ)*v2 V 17 (0) (0)+(30:ℚ)*v2 V 18 (0) (0)+(146:ℚ)*v2 V 26 (-2) (0)+(693:ℚ)*v2 V 26 (0) (0)+(401:ℚ)*v2 V 26 (1) (0)+(4667:ℚ)*v2 V 27 (1) (0)+(146:ℚ)*v2 V 26 (2) (0)+(146:ℚ)*v2 V 30 (3) (0)+(146:ℚ)*v2 V 26 (4) (0)+(292:ℚ)*v2 V 28 (4) (0)+(146:ℚ)*v2 V 26 (5) (0)+(693:ℚ)*v2 V 22 (0) (0)+(73:ℚ)*v2 V 32 (0) (0)+(1015:ℚ)*v2 V 34 (0) (0)+(10208:ℚ)*v2 V 35 (2) (0)+(490:ℚ)*v2 V 47 (0) (0)+(1422:ℚ)*v2 V 14 (0) (0)+(490:ℚ)*v2 V 15 (0) (0)+(6000:ℚ)*v2 V 36 (3) (0)+(-30000:ℚ)*v2 V 42 (2) (0)+(-30000:ℚ)*v2 V 38 (2) (0)+(-30000:ℚ)*v2 V 39 (2) (0)+(-30000:ℚ)*v2 V 40 (2) (0)+(6000:ℚ)*v2 V 37 (3) (0)+(-6000:ℚ)*v2 V 41 (3) (0)+(-6000:ℚ)*v2 V 42 (3) (0)+(6000:ℚ)*v2 V 38 (3) (0)+(6000:ℚ)*v2 V 39 (3) (0)+(6000:ℚ)*v2 V 40 (3) (0)+(6000:ℚ)*v2 V 37 (4) (0)+(-5111:ℚ)*v2 V 41 (4) (0)+(-1778:ℚ)*v2 V 42 (4) (0)+(4222:ℚ)*v2 V 38 (4) (0)+(889:ℚ)*v2 V 39 (4) (0)+(889:ℚ)*v2 V 40 (4) (0)+(1452:ℚ)*V.T+(3000:ℚ)*((7:ℚ)*V.v 3 3 - (zL 7 3).foldl (fun acc p=>if p.1== 3 then acc+((7 - 1 - 3 - (if 2≤3+p.2 then 1 else 0):Nat):ℚ)*V.Z 3 p.1 p.2 else acc) 0)≤0:=by
  have hs:=add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (e) (g)) (j)) (l)) (o)) (r)) (t)) (w)) (z)) (hb)) (hd)) (hg)) (hi)) (hk)) (hm)) (hp)) (hr)) (hv)) (hx)) (hz)) (hab)) (had)) (haf)) (hah)) (haj)) (hal)) (han)) (hap)) (har)) (hat)) (hav)) (hax)) (haz)) (hbb)) (hbd)) (hbf)) (hbg)) (hbh);simpa only[add_zero,add_assoc] using hs
 have hbl:(2643:ℚ)*v2 V 16 (0) (0)+(-784:ℚ)*v2 V 17 (0) (0)+(30:ℚ)*v2 V 18 (0) (0)+(146:ℚ)*v2 V 26 (-2) (0)+(693:ℚ)*v2 V 26 (0) (0)+(401:ℚ)*v2 V 26 (1) (0)+(4667:ℚ)*v2 V 27 (1) (0)+(146:ℚ)*v2 V 26 (2) (0)+(146:ℚ)*v2 V 30 (3) (0)+(146:ℚ)*v2 V 26 (4) (0)+(292:ℚ)*v2 V 28 (4) (0)+(146:ℚ)*v2 V 26 (5) (0)+(693:ℚ)*v2 V 22 (0) (0)+(73:ℚ)*v2 V 32 (0) (0)+(1015:ℚ)*v2 V 34 (0) (0)+(10208:ℚ)*v2 V 35 (2) (0)+(490:ℚ)*v2 V 47 (0) (0)+(1422:ℚ)*v2 V 14 (0) (0)+(490:ℚ)*v2 V 15 (0) (0)+(6000:ℚ)*v2 V 36 (3) (0)+(-30000:ℚ)*v2 V 42 (2) (0)+(-30000:ℚ)*v2 V 38 (2) (0)+(-30000:ℚ)*v2 V 39 (2) (0)+(-30000:ℚ)*v2 V 40 (2) (0)+(6000:ℚ)*v2 V 37 (3) (0)+(-6000:ℚ)*v2 V 41 (3) (0)+(-6000:ℚ)*v2 V 42 (3) (0)+(6000:ℚ)*v2 V 38 (3) (0)+(6000:ℚ)*v2 V 39 (3) (0)+(6000:ℚ)*v2 V 40 (3) (0)+(6000:ℚ)*v2 V 37 (4) (0)+(-5111:ℚ)*v2 V 41 (4) (0)+(-1778:ℚ)*v2 V 42 (4) (0)+(4222:ℚ)*v2 V 38 (4) (0)+(889:ℚ)*v2 V 39 (4) (0)+(889:ℚ)*v2 V 40 (4) (0)+(1452:ℚ)*V.T+(3000:ℚ)*((7:ℚ)*V.v 3 3 - (zL 7 3).foldl (fun acc p=>if p.1== 3 then acc+((7 - 1 - 3 - (if 2≤3+p.2 then 1 else 0):Nat):ℚ)*V.Z 3 p.1 p.2 else acc) 0)=(637:ℚ)*V.p (-1) (-2)+(564:ℚ)*V.p (-1) (0)+((-19:ℚ) / 64)*V.p (-1) (1)+(-1:ℚ)*V.p (-1) (2)+(-1:ℚ)*V.p (-1) (3)+(-2:ℚ)*V.p (-1) (4)+((5245:ℚ) / 32)*V.p (0) (0)+((-3:ℚ) / 32)*V.p (0) (1)+((118959:ℚ) / 128)*V.p (1) (0)+((9263:ℚ) / 128)*V.p (1) (1)+((-81:ℚ) / 128)*V.p (1) (2)+((-81:ℚ) / 128)*V.p (1) (3)+((303:ℚ) / 128)*V.p (1) (4)+((-1105:ℚ) / 128)*V.p (2) (-2)+((199599:ℚ) / 128)*V.p (2) (0)+((19:ℚ) / 8)*V.x (-1) (-2) 1 2+((19:ℚ) / 8)*V.x (-1) (-2) 2 2+((21:ℚ) / 4)*V.x (-1) (0) 0 2+((70035:ℚ) / 8)*V.x (-1) (0) 1 2+((70035:ℚ) / 8)*V.x (-1) (0) 2 2+((1:ℚ) / 4)*V.x (-1) (1) 0 2+((32659:ℚ) / 8)*V.x (-1) (1) 1 2+((32659:ℚ) / 8)*V.x (-1) (1) 2 2+((5845:ℚ) / 4)*V.x (-1) (2) 0 2+((19:ℚ) / 8)*V.x (-1) (2) 1 2+((19:ℚ) / 8)*V.x (-1) (2) 2 2+((19:ℚ) / 8)*V.x (-1) (3) 1 2+((19:ℚ) / 8)*V.x (-1) (3) 2 2+((19:ℚ) / 8)*V.x (-1) (4) 1 2+((19:ℚ) / 8)*V.x (-1) (4) 2 2+((19:ℚ) / 8)*V.x (-1) (5) 1 2+((19:ℚ) / 8)*V.x (-1) (5) 2 2+((21:ℚ) / 4)*V.x (0) (0) 0 2+((70035:ℚ) / 8)*V.x (0) (0) 1 2+((70035:ℚ) / 8)*V.x (0) (0) 2 2+((19:ℚ) / 8)*V.x (0) (1) 1 2+((19:ℚ) / 8)*V.x (0) (1) 2 2+(-6000:ℚ)*V.rho+(6000:ℚ)*V.Z 3 0 3+(18000:ℚ)*V.Z 3 0 4+(36000:ℚ)*V.Z 3 0 5+(60000:ℚ)*V.Z 3 0 6+(90000:ℚ)*V.Z 3 0 7+(6000:ℚ)*V.Z 3 1 2+(18000:ℚ)*V.Z 3 1 3+(36000:ℚ)*V.Z 3 1 4+(60000:ℚ)*V.Z 3 1 5+(90000:ℚ)*V.Z 3 1 6+(6000:ℚ)*V.Z 3 2 1+(18000:ℚ)*V.Z 3 2 2+(36000:ℚ)*V.Z 3 2 3+(60000:ℚ)*V.Z 3 2 4+(90000:ℚ)*V.Z 3 2 5+(12000:ℚ)*V.Z 3 3 1+(30000:ℚ)*V.Z 3 3 2+(54000:ℚ)*V.Z 3 3 3+(84000:ℚ)*V.Z 3 3 4+(18000:ℚ)*V.Z 3 4 0+(36000:ℚ)*V.Z 3 4 1+(60000:ℚ)*V.Z 3 4 2+(90000:ℚ)*V.Z 3 4 3+(36000:ℚ)*V.Z 3 5 0+(60000:ℚ)*V.Z 3 5 1+(90000:ℚ)*V.Z 3 5 2+(4222:ℚ)*V.Z 4 0 1+(3333:ℚ)*V.Z 4 0 2+(3333:ℚ)*V.Z 4 0 3+(4222:ℚ)*V.Z 4 0 4+(6000:ℚ)*V.Z 4 0 5+(8667:ℚ)*V.Z 4 0 6+(12223:ℚ)*V.Z 4 0 7+(889:ℚ)*V.Z 4 1 0+(889:ℚ)*V.Z 4 1 3+(2667:ℚ)*V.Z 4 1 4+(5334:ℚ)*V.Z 4 1 5+(8890:ℚ)*V.Z 4 1 6+(889:ℚ)*V.Z 4 2 2+(2667:ℚ)*V.Z 4 2 3+(5334:ℚ)*V.Z 4 2 4+(8890:ℚ)*V.Z 4 2 5+(3333:ℚ)*V.Z 4 3 0+(4222:ℚ)*V.Z 4 3 1+(6000:ℚ)*V.Z 4 3 2+(8667:ℚ)*V.Z 4 3 3+(12223:ℚ)*V.Z 4 3 4+(10888:ℚ)*V.Z 4 4 0+(12666:ℚ)*V.Z 4 4 1+(15333:ℚ)*V.Z 4 4 2+(18889:ℚ)*V.Z 4 4 3+(21000:ℚ)*V.v 3 3+(- ((-16218239:ℚ) / 2688)):=by
  simp only[v2,hn,Int.toNat_natCast,show (Int.ofNat 2).toNat=2 from rfl,show (Int.ofNat 3).toNat=3 from rfl,show (Int.ofNat 4).toNat=4 from rfl,show ((Int.ofNat 2).toNat:ℚ)=2 from rfl,show ((Int.ofNat 3).toNat:ℚ)=3 from rfl,show ((Int.ofNat 4).toNat:ℚ)=4 from rfl,nco,show (2:Int).toNat=2 from rfl,show (3:Int).toNat=3 from rfl,show (4:Int).toNat=4 from rfl,a,b,c,vc,vp,medD,mN,vA,vC,vw,vE,vI,vn,v5,iComb,vu,vD,List.foldl_cons,List.foldl_nil,List.filter_cons,List.filter_nil,qmc,List.map_nil,List.range,List.range.loop,List.append_cons,List.append_nil,Nat.choose,beq_iff_eq,decide_true,decide_false,itt,itf,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.true_or,Bool.false_or,Bool.or_true,Bool.or_false,Bool.not_true,Bool.not_false];simp (config:={zeta:=true}) only [Int.toNat];norm_num;ring
 have hbm:(0:ℚ)≤(637:ℚ)*V.p (-1) (-2):=mul_nonneg (by norm_num) (hF.1 (-1) (-2)).1
 have hbn:(0:ℚ)≤(564:ℚ)*V.p (-1) (0):=mul_nonneg (by norm_num) (hF.1 (-1) (0)).1
 have hbo:((-19:ℚ) / 64)≤((-19:ℚ) / 64)*V.p (-1) (1):=by have h1:=(hF.1 (-1) (1)).2;linarith
 have hbp:(-1:ℚ)≤(-1:ℚ)*V.p (-1) (2):=by have h1:=(hF.1 (-1) (2)).2;linarith
 have hbq:(-1:ℚ)≤(-1:ℚ)*V.p (-1) (3):=by have h1:=(hF.1 (-1) (3)).2;linarith
 have hbr:(-2:ℚ)≤(-2:ℚ)*V.p (-1) (4):=by have h1:=(hF.1 (-1) (4)).2;linarith
 have hbs:(0:ℚ)≤((5245:ℚ) / 32)*V.p (0) (0):=mul_nonneg (by norm_num) (hF.1 (0) (0)).1
 have hbt:((-3:ℚ) / 32)≤((-3:ℚ) / 32)*V.p (0) (1):=by have h1:=(hF.1 (0) (1)).2;linarith
 have hbu:(0:ℚ)≤((118959:ℚ) / 128)*V.p (1) (0):=mul_nonneg (by norm_num) (hF.1 (1) (0)).1
 have hbv:(0:ℚ)≤((9263:ℚ) / 128)*V.p (1) (1):=mul_nonneg (by norm_num) (hF.1 (1) (1)).1
 have hbw:((-81:ℚ) / 128)≤((-81:ℚ) / 128)*V.p (1) (2):=by have h1:=(hF.1 (1) (2)).2;linarith
 have hbx:((-81:ℚ) / 128)≤((-81:ℚ) / 128)*V.p (1) (3):=by have h1:=(hF.1 (1) (3)).2;linarith
 have hby:(0:ℚ)≤((303:ℚ) / 128)*V.p (1) (4):=mul_nonneg (by norm_num) (hF.1 (1) (4)).1
 have hbz:((-1105:ℚ) / 128)≤((-1105:ℚ) / 128)*V.p (2) (-2):=by have h1:=(hF.1 (2) (-2)).2;linarith
 have hca:(0:ℚ)≤((199599:ℚ) / 128)*V.p (2) (0):=mul_nonneg (by norm_num) (hF.1 (2) (0)).1
 have hcb:(0:ℚ)≤((19:ℚ) / 8)*V.x (-1) (-2) 1 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (-2) 1 2).1
 have hcc:(0:ℚ)≤((19:ℚ) / 8)*V.x (-1) (-2) 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (-2) 2 2).1
 have hcd:(0:ℚ)≤((21:ℚ) / 4)*V.x (-1) (0) 0 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (0) 0 2).1
 have hce:(0:ℚ)≤((70035:ℚ) / 8)*V.x (-1) (0) 1 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (0) 1 2).1
 have hcf:(0:ℚ)≤((70035:ℚ) / 8)*V.x (-1) (0) 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (0) 2 2).1
 have hcg:(0:ℚ)≤((1:ℚ) / 4)*V.x (-1) (1) 0 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (1) 0 2).1
 have hch:(0:ℚ)≤((32659:ℚ) / 8)*V.x (-1) (1) 1 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (1) 1 2).1
 have hci:(0:ℚ)≤((32659:ℚ) / 8)*V.x (-1) (1) 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (1) 2 2).1
 have hcj:(0:ℚ)≤((5845:ℚ) / 4)*V.x (-1) (2) 0 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (2) 0 2).1
 have hck:(0:ℚ)≤((19:ℚ) / 8)*V.x (-1) (2) 1 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (2) 1 2).1
 have hcl:(0:ℚ)≤((19:ℚ) / 8)*V.x (-1) (2) 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (2) 2 2).1
 have hcm:(0:ℚ)≤((19:ℚ) / 8)*V.x (-1) (3) 1 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (3) 1 2).1
 have hco:(0:ℚ)≤((19:ℚ) / 8)*V.x (-1) (3) 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (3) 2 2).1
 have hcp:(0:ℚ)≤((19:ℚ) / 8)*V.x (-1) (4) 1 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (4) 1 2).1
 have hcq:(0:ℚ)≤((19:ℚ) / 8)*V.x (-1) (4) 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (4) 2 2).1
 have hcr:(0:ℚ)≤((19:ℚ) / 8)*V.x (-1) (5) 1 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (5) 1 2).1
 have hcs:(0:ℚ)≤((19:ℚ) / 8)*V.x (-1) (5) 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (5) 2 2).1
 have hct:(0:ℚ)≤((21:ℚ) / 4)*V.x (0) (0) 0 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (0) (0) 0 2).1
 have hcu:(0:ℚ)≤((70035:ℚ) / 8)*V.x (0) (0) 1 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (0) (0) 1 2).1
 have hcv:(0:ℚ)≤((70035:ℚ) / 8)*V.x (0) (0) 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (0) (0) 2 2).1
 have hcw:(0:ℚ)≤((19:ℚ) / 8)*V.x (0) (1) 1 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (0) (1) 1 2).1
 have hcx:(0:ℚ)≤((19:ℚ) / 8)*V.x (0) (1) 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (0) (1) 2 2).1
 have hcy:((-47625:ℚ) / 8)≤(-6000:ℚ)*V.rho:=by have h1:=hF.2.2.2.2.1.2;rw[hn] at h1;norm_num [mN] at h1;linarith
 have hcz:(0:ℚ)≤(6000:ℚ)*V.Z 3 0 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 0 3)
 have hda:(0:ℚ)≤(18000:ℚ)*V.Z 3 0 4:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 0 4)
 have hdb:(0:ℚ)≤(36000:ℚ)*V.Z 3 0 5:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 0 5)
 have hdc:(0:ℚ)≤(60000:ℚ)*V.Z 3 0 6:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 0 6)
 have hdd:(0:ℚ)≤(90000:ℚ)*V.Z 3 0 7:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 0 7)
 have hde:(0:ℚ)≤(6000:ℚ)*V.Z 3 1 2:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 1 2)
 have hdf:(0:ℚ)≤(18000:ℚ)*V.Z 3 1 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 1 3)
 have hdg:(0:ℚ)≤(36000:ℚ)*V.Z 3 1 4:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 1 4)
 have hdh:(0:ℚ)≤(60000:ℚ)*V.Z 3 1 5:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 1 5)
 have hdi:(0:ℚ)≤(90000:ℚ)*V.Z 3 1 6:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 1 6)
 have hdj:(0:ℚ)≤(6000:ℚ)*V.Z 3 2 1:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 2 1)
 have hdk:(0:ℚ)≤(18000:ℚ)*V.Z 3 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 2 2)
 have hdl:(0:ℚ)≤(36000:ℚ)*V.Z 3 2 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 2 3)
 have hdm:(0:ℚ)≤(60000:ℚ)*V.Z 3 2 4:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 2 4)
 have hdn:(0:ℚ)≤(90000:ℚ)*V.Z 3 2 5:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 2 5)
 have hdo:(0:ℚ)≤(12000:ℚ)*V.Z 3 3 1:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 3 1)
 have hdp:(0:ℚ)≤(30000:ℚ)*V.Z 3 3 2:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 3 2)
 have hdq:(0:ℚ)≤(54000:ℚ)*V.Z 3 3 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 3 3)
 have hdr:(0:ℚ)≤(84000:ℚ)*V.Z 3 3 4:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 3 4)
 have hds:(0:ℚ)≤(18000:ℚ)*V.Z 3 4 0:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 4 0)
 have hdt:(0:ℚ)≤(36000:ℚ)*V.Z 3 4 1:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 4 1)
 have hdu:(0:ℚ)≤(60000:ℚ)*V.Z 3 4 2:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 4 2)
 have hdv:(0:ℚ)≤(90000:ℚ)*V.Z 3 4 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 4 3)
 have hdw:(0:ℚ)≤(36000:ℚ)*V.Z 3 5 0:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 5 0)
 have hdx:(0:ℚ)≤(60000:ℚ)*V.Z 3 5 1:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 5 1)
 have hdy:(0:ℚ)≤(90000:ℚ)*V.Z 3 5 2:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 5 2)
 have hdz:(0:ℚ)≤(4222:ℚ)*V.Z 4 0 1:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 0 1)
 have hea:(0:ℚ)≤(3333:ℚ)*V.Z 4 0 2:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 0 2)
 have heb:(0:ℚ)≤(3333:ℚ)*V.Z 4 0 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 0 3)
 have hec:(0:ℚ)≤(4222:ℚ)*V.Z 4 0 4:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 0 4)
 have hed:(0:ℚ)≤(6000:ℚ)*V.Z 4 0 5:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 0 5)
 have hee:(0:ℚ)≤(8667:ℚ)*V.Z 4 0 6:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 0 6)
 have hef:(0:ℚ)≤(12223:ℚ)*V.Z 4 0 7:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 0 7)
 have heg:(0:ℚ)≤(889:ℚ)*V.Z 4 1 0:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 1 0)
 have heh:(0:ℚ)≤(889:ℚ)*V.Z 4 1 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 1 3)
 have hei:(0:ℚ)≤(2667:ℚ)*V.Z 4 1 4:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 1 4)
 have hej:(0:ℚ)≤(5334:ℚ)*V.Z 4 1 5:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 1 5)
 have hek:(0:ℚ)≤(8890:ℚ)*V.Z 4 1 6:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 1 6)
 have hel:(0:ℚ)≤(889:ℚ)*V.Z 4 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 2 2)
 have hem:(0:ℚ)≤(2667:ℚ)*V.Z 4 2 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 2 3)
 have hen:(0:ℚ)≤(5334:ℚ)*V.Z 4 2 4:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 2 4)
 have heo:(0:ℚ)≤(8890:ℚ)*V.Z 4 2 5:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 2 5)
 have hep:(0:ℚ)≤(3333:ℚ)*V.Z 4 3 0:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 3 0)
 have heq:(0:ℚ)≤(4222:ℚ)*V.Z 4 3 1:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 3 1)
 have her:(0:ℚ)≤(6000:ℚ)*V.Z 4 3 2:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 3 2)
 have hes:(0:ℚ)≤(8667:ℚ)*V.Z 4 3 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 3 3)
 have het:(0:ℚ)≤(12223:ℚ)*V.Z 4 3 4:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 3 4)
 have heu:(0:ℚ)≤(10888:ℚ)*V.Z 4 4 0:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 4 0)
 have hev:(0:ℚ)≤(12666:ℚ)*V.Z 4 4 1:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 4 1)
 have hew:(0:ℚ)≤(15333:ℚ)*V.Z 4 4 2:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 4 2)
 have hex:(0:ℚ)≤(18889:ℚ)*V.Z 4 4 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 4 3)
 have hey:(0:ℚ)≤(21000:ℚ)*V.v 3 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.2.1 3 3)
 have hez:=add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (hbm) (hbn)) (hbo)) (hbp)) (hbq)) (hbr)) (hbs)) (hbt)) (hbu)) (hbv)) (hbw)) (hbx)) (hby)) (hbz)) (hca)) (hcb)) (hcc)) (hcd)) (hce)) (hcf)) (hcg)) (hch)) (hci)) (hcj)) (hck)) (hcl)) (hcm)) (hco)) (hcp)) (hcq)) (hcr)) (hcs)) (hct)) (hcu)) (hcv)) (hcw)) (hcx)) (hcy)) (hcz)) (hda)) (hdb)) (hdc)) (hdd)) (hde)) (hdf)) (hdg)) (hdh)) (hdi)) (hdj)) (hdk)) (hdl)) (hdm)) (hdn)) (hdo)) (hdp)) (hdq)) (hdr)) (hds)) (hdt)) (hdu)) (hdv)) (hdw)) (hdx)) (hdy)) (hdz)) (hea)) (heb)) (hec)) (hed)) (hee)) (hef)) (heg)) (heh)) (hei)) (hej)) (hek)) (hel)) (hem)) (hen)) (heo)) (hep)) (heq)) (her)) (hes)) (het)) (heu)) (hev)) (hew)) (hex)) (hey)
 have hfa:((-763829:ℚ) / 128)≤(637:ℚ)*V.p (-1) (-2)+(564:ℚ)*V.p (-1) (0)+((-19:ℚ) / 64)*V.p (-1) (1)+(-1:ℚ)*V.p (-1) (2)+(-1:ℚ)*V.p (-1) (3)+(-2:ℚ)*V.p (-1) (4)+((5245:ℚ) / 32)*V.p (0) (0)+((-3:ℚ) / 32)*V.p (0) (1)+((118959:ℚ) / 128)*V.p (1) (0)+((9263:ℚ) / 128)*V.p (1) (1)+((-81:ℚ) / 128)*V.p (1) (2)+((-81:ℚ) / 128)*V.p (1) (3)+((303:ℚ) / 128)*V.p (1) (4)+((-1105:ℚ) / 128)*V.p (2) (-2)+((199599:ℚ) / 128)*V.p (2) (0)+((19:ℚ) / 8)*V.x (-1) (-2) 1 2+((19:ℚ) / 8)*V.x (-1) (-2) 2 2+((21:ℚ) / 4)*V.x (-1) (0) 0 2+((70035:ℚ) / 8)*V.x (-1) (0) 1 2+((70035:ℚ) / 8)*V.x (-1) (0) 2 2+((1:ℚ) / 4)*V.x (-1) (1) 0 2+((32659:ℚ) / 8)*V.x (-1) (1) 1 2+((32659:ℚ) / 8)*V.x (-1) (1) 2 2+((5845:ℚ) / 4)*V.x (-1) (2) 0 2+((19:ℚ) / 8)*V.x (-1) (2) 1 2+((19:ℚ) / 8)*V.x (-1) (2) 2 2+((19:ℚ) / 8)*V.x (-1) (3) 1 2+((19:ℚ) / 8)*V.x (-1) (3) 2 2+((19:ℚ) / 8)*V.x (-1) (4) 1 2+((19:ℚ) / 8)*V.x (-1) (4) 2 2+((19:ℚ) / 8)*V.x (-1) (5) 1 2+((19:ℚ) / 8)*V.x (-1) (5) 2 2+((21:ℚ) / 4)*V.x (0) (0) 0 2+((70035:ℚ) / 8)*V.x (0) (0) 1 2+((70035:ℚ) / 8)*V.x (0) (0) 2 2+((19:ℚ) / 8)*V.x (0) (1) 1 2+((19:ℚ) / 8)*V.x (0) (1) 2 2+(-6000:ℚ)*V.rho+(6000:ℚ)*V.Z 3 0 3+(18000:ℚ)*V.Z 3 0 4+(36000:ℚ)*V.Z 3 0 5+(60000:ℚ)*V.Z 3 0 6+(90000:ℚ)*V.Z 3 0 7+(6000:ℚ)*V.Z 3 1 2+(18000:ℚ)*V.Z 3 1 3+(36000:ℚ)*V.Z 3 1 4+(60000:ℚ)*V.Z 3 1 5+(90000:ℚ)*V.Z 3 1 6+(6000:ℚ)*V.Z 3 2 1+(18000:ℚ)*V.Z 3 2 2+(36000:ℚ)*V.Z 3 2 3+(60000:ℚ)*V.Z 3 2 4+(90000:ℚ)*V.Z 3 2 5+(12000:ℚ)*V.Z 3 3 1+(30000:ℚ)*V.Z 3 3 2+(54000:ℚ)*V.Z 3 3 3+(84000:ℚ)*V.Z 3 3 4+(18000:ℚ)*V.Z 3 4 0+(36000:ℚ)*V.Z 3 4 1+(60000:ℚ)*V.Z 3 4 2+(90000:ℚ)*V.Z 3 4 3+(36000:ℚ)*V.Z 3 5 0+(60000:ℚ)*V.Z 3 5 1+(90000:ℚ)*V.Z 3 5 2+(4222:ℚ)*V.Z 4 0 1+(3333:ℚ)*V.Z 4 0 2+(3333:ℚ)*V.Z 4 0 3+(4222:ℚ)*V.Z 4 0 4+(6000:ℚ)*V.Z 4 0 5+(8667:ℚ)*V.Z 4 0 6+(12223:ℚ)*V.Z 4 0 7+(889:ℚ)*V.Z 4 1 0+(889:ℚ)*V.Z 4 1 3+(2667:ℚ)*V.Z 4 1 4+(5334:ℚ)*V.Z 4 1 5+(8890:ℚ)*V.Z 4 1 6+(889:ℚ)*V.Z 4 2 2+(2667:ℚ)*V.Z 4 2 3+(5334:ℚ)*V.Z 4 2 4+(8890:ℚ)*V.Z 4 2 5+(3333:ℚ)*V.Z 4 3 0+(4222:ℚ)*V.Z 4 3 1+(6000:ℚ)*V.Z 4 3 2+(8667:ℚ)*V.Z 4 3 3+(12223:ℚ)*V.Z 4 3 4+(10888:ℚ)*V.Z 4 4 0+(12666:ℚ)*V.Z 4 4 1+(15333:ℚ)*V.Z 4 4 2+(18889:ℚ)*V.Z 4 4 3+(21000:ℚ)*V.v 3 3:=by
  have hcn:((0:ℚ)+(0:ℚ)+((-19:ℚ) / 64)+(-1:ℚ)+(-1:ℚ)+(-2:ℚ)+(0:ℚ)+((-3:ℚ) / 32)+(0:ℚ)+(0:ℚ)+((-81:ℚ) / 128)+((-81:ℚ) / 128)+(0:ℚ)+((-1105:ℚ) / 128)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+((-47625:ℚ) / 8)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ))=((-763829:ℚ) / 128):=by norm_num
  rw[← hcn];simpa only[add_assoc] using hez
 have h1:(637:ℚ)*V.p (-1) (-2)+(564:ℚ)*V.p (-1) (0)+((-19:ℚ) / 64)*V.p (-1) (1)+(-1:ℚ)*V.p (-1) (2)+(-1:ℚ)*V.p (-1) (3)+(-2:ℚ)*V.p (-1) (4)+((5245:ℚ) / 32)*V.p (0) (0)+((-3:ℚ) / 32)*V.p (0) (1)+((118959:ℚ) / 128)*V.p (1) (0)+((9263:ℚ) / 128)*V.p (1) (1)+((-81:ℚ) / 128)*V.p (1) (2)+((-81:ℚ) / 128)*V.p (1) (3)+((303:ℚ) / 128)*V.p (1) (4)+((-1105:ℚ) / 128)*V.p (2) (-2)+((199599:ℚ) / 128)*V.p (2) (0)+((19:ℚ) / 8)*V.x (-1) (-2) 1 2+((19:ℚ) / 8)*V.x (-1) (-2) 2 2+((21:ℚ) / 4)*V.x (-1) (0) 0 2+((70035:ℚ) / 8)*V.x (-1) (0) 1 2+((70035:ℚ) / 8)*V.x (-1) (0) 2 2+((1:ℚ) / 4)*V.x (-1) (1) 0 2+((32659:ℚ) / 8)*V.x (-1) (1) 1 2+((32659:ℚ) / 8)*V.x (-1) (1) 2 2+((5845:ℚ) / 4)*V.x (-1) (2) 0 2+((19:ℚ) / 8)*V.x (-1) (2) 1 2+((19:ℚ) / 8)*V.x (-1) (2) 2 2+((19:ℚ) / 8)*V.x (-1) (3) 1 2+((19:ℚ) / 8)*V.x (-1) (3) 2 2+((19:ℚ) / 8)*V.x (-1) (4) 1 2+((19:ℚ) / 8)*V.x (-1) (4) 2 2+((19:ℚ) / 8)*V.x (-1) (5) 1 2+((19:ℚ) / 8)*V.x (-1) (5) 2 2+((21:ℚ) / 4)*V.x (0) (0) 0 2+((70035:ℚ) / 8)*V.x (0) (0) 1 2+((70035:ℚ) / 8)*V.x (0) (0) 2 2+((19:ℚ) / 8)*V.x (0) (1) 1 2+((19:ℚ) / 8)*V.x (0) (1) 2 2+(-6000:ℚ)*V.rho+(6000:ℚ)*V.Z 3 0 3+(18000:ℚ)*V.Z 3 0 4+(36000:ℚ)*V.Z 3 0 5+(60000:ℚ)*V.Z 3 0 6+(90000:ℚ)*V.Z 3 0 7+(6000:ℚ)*V.Z 3 1 2+(18000:ℚ)*V.Z 3 1 3+(36000:ℚ)*V.Z 3 1 4+(60000:ℚ)*V.Z 3 1 5+(90000:ℚ)*V.Z 3 1 6+(6000:ℚ)*V.Z 3 2 1+(18000:ℚ)*V.Z 3 2 2+(36000:ℚ)*V.Z 3 2 3+(60000:ℚ)*V.Z 3 2 4+(90000:ℚ)*V.Z 3 2 5+(12000:ℚ)*V.Z 3 3 1+(30000:ℚ)*V.Z 3 3 2+(54000:ℚ)*V.Z 3 3 3+(84000:ℚ)*V.Z 3 3 4+(18000:ℚ)*V.Z 3 4 0+(36000:ℚ)*V.Z 3 4 1+(60000:ℚ)*V.Z 3 4 2+(90000:ℚ)*V.Z 3 4 3+(36000:ℚ)*V.Z 3 5 0+(60000:ℚ)*V.Z 3 5 1+(90000:ℚ)*V.Z 3 5 2+(4222:ℚ)*V.Z 4 0 1+(3333:ℚ)*V.Z 4 0 2+(3333:ℚ)*V.Z 4 0 3+(4222:ℚ)*V.Z 4 0 4+(6000:ℚ)*V.Z 4 0 5+(8667:ℚ)*V.Z 4 0 6+(12223:ℚ)*V.Z 4 0 7+(889:ℚ)*V.Z 4 1 0+(889:ℚ)*V.Z 4 1 3+(2667:ℚ)*V.Z 4 1 4+(5334:ℚ)*V.Z 4 1 5+(8890:ℚ)*V.Z 4 1 6+(889:ℚ)*V.Z 4 2 2+(2667:ℚ)*V.Z 4 2 3+(5334:ℚ)*V.Z 4 2 4+(8890:ℚ)*V.Z 4 2 5+(3333:ℚ)*V.Z 4 3 0+(4222:ℚ)*V.Z 4 3 1+(6000:ℚ)*V.Z 4 3 2+(8667:ℚ)*V.Z 4 3 3+(12223:ℚ)*V.Z 4 3 4+(10888:ℚ)*V.Z 4 4 0+(12666:ℚ)*V.Z 4 4 1+(15333:ℚ)*V.Z 4 4 2+(18889:ℚ)*V.Z 4 4 3+(21000:ℚ)*V.v 3 3+(- ((-16218239:ℚ) / 2688))≤0:=hbl ▸ hbk;have h2:=add_le_add hfa (le_refl (- ((-16218239:ℚ) / 2688)))
 have hpos:=lt_of_lt_of_le (by norm_num:(0:ℚ)<((88915:ℚ) / 1344)) (le_trans (le_of_eq (by norm_num)) h2)
 exact not_lt_of_ge h1 hpos
set_option maxHeartbeats 1600000 in
theorem n7_T3_unsat (V:MedVars) (hn:V.n=7) (hf:V.hFix=2) (hu:V.uWin=5)
 (hF:mF V)
 (hT3:V.T=(3:ℚ) / 21)
 (hC30:(3:ℚ) / 128≤((zL 7 4).filter (fun p=>3≤ p.1)).foldl (fun acc p=>acc+V.Z 4 p.1 p.2) 0)
 (hC03:(1:ℚ) / 128≤((zL 7 4).filter (fun p=>3≤ p.2)).foldl (fun acc p=>acc+V.Z 4 p.1 p.2) 0):False:=by
 have a:zL 7 2=[(1,0)]:=by decide
 have b:zL 7 3=[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(5,0),(5,1),(5,2)]:=by decide
 have c:zL 7 4=[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3)]:=by decide
 have d:=hF.2.2.2.2.2.2.2.2.2.2 16 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 16=true)] at d
 have e:(27070:ℚ)*v2 V 16 (0) (0)≤0:=by rw[d];norm_num
 have f:=hF.2.2.2.2.2.2.2.2.2.2 17 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 17=true)] at f
 have g:(-3691:ℚ)*v2 V 17 (0) (0)≤0:=by rw[f];norm_num
 have h:=hF.2.2.2.2.2.2.2.2.2.2 18 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 18=true)] at h
 have j:(117:ℚ)*v2 V 18 (0) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) h
 have k:=hF.2.2.2.2.2.2.2.2.2.2 26 (-2) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 26=true)] at k
 have l:(2461:ℚ)*v2 V 26 (-2) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) k
 have m:=hF.2.2.2.2.2.2.2.2.2.2 26 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 26=true)] at m
 have o:(4922:ℚ)*v2 V 26 (0) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) m
 have q:=hF.2.2.2.2.2.2.2.2.2.2 26 (1) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 26=true)] at q
 have r:(2461:ℚ)*v2 V 26 (1) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) q
 have s:=hF.2.2.2.2.2.2.2.2.2.2 27 (1) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 27=true)] at s
 have t:(39375:ℚ)*v2 V 27 (1) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) s
 have u:=hF.2.2.2.2.2.2.2.2.2.2 26 (2) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 26=true)] at u
 have w:(2461:ℚ)*v2 V 26 (2) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) u
 have y:=hF.2.2.2.2.2.2.2.2.2.2 26 (3) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 26=true)] at y
 have z:(2461:ℚ)*v2 V 26 (3) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) y
 have ha:=hF.2.2.2.2.2.2.2.2.2.2 28 (3) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 28=true)] at ha
 have hb:(8613:ℚ)*v2 V 28 (3) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) ha
 have hc:=hF.2.2.2.2.2.2.2.2.2.2 30 (4) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 30=true)] at hc
 have hd:(2461:ℚ)*v2 V 30 (4) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) hc
 have he:=hF.2.2.2.2.2.2.2.2.2.2 26 (5) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 26=true)] at he
 have hg:(2461:ℚ)*v2 V 26 (5) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) he
 have hh:=hF.2.2.2.2.2.2.2.2.2.2 28 (5) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 28=true)] at hh
 have hi:(2461:ℚ)*v2 V 28 (5) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) hh
 have hj:=hF.2.2.2.2.2.2.2.2.2.2 22 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 22=true)] at hj
 have hk:(4922:ℚ)*v2 V 22 (0) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) hj
 have hl:=hF.2.2.2.2.2.2.2.2.2.2 32 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 32=true)] at hl
 have hm:(1230:ℚ)*v2 V 32 (0) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) hl
 have ho:=hF.2.2.2.2.2.2.2.2.2.2 34 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 34=true)] at ho
 have hp:(8613:ℚ)*v2 V 34 (0) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) ho
 have hq:=hF.2.2.2.2.2.2.2.2.2.2 35 (2) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 35=true)] at hq
 have hr:(39375:ℚ)*v2 V 35 (2) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) hq
 have ht:=hF.2.2.2.2.2.2.2.2.2.2 47 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 47=true)] at ht
 have hv:(352:ℚ)*v2 V 47 (0) (0)≤0:=by rw[ht];norm_num
 have hw:=hF.2.2.2.2.2.2.2.2.2.2 14 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 14=true)] at hw
 have hx:(6152:ℚ)*v2 V 14 (0) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) hw
 have hy:=hF.2.2.2.2.2.2.2.2.2.2 15 (0) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 15=true)] at hy
 have hz:(352:ℚ)*v2 V 15 (0) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) hy
 have haa:=hF.2.2.2.2.2.2.2.2.2.2 36 (3) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 36=true)] at haa
 have hab:(60000:ℚ)*v2 V 36 (3) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) haa
 have hac:=hF.2.2.2.2.2.2.2.2.2.2 42 (2) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 42=true)] at hac
 have had:(-300000:ℚ)*v2 V 42 (2) (0)≤0:=by rw[hac];norm_num
 have hae:=hF.2.2.2.2.2.2.2.2.2.2 38 (2) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 38=true)] at hae
 have haf:(-300000:ℚ)*v2 V 38 (2) (0)≤0:=by rw[hae];norm_num
 have hag:=hF.2.2.2.2.2.2.2.2.2.2 39 (2) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 39=true)] at hag
 have hah:(-300000:ℚ)*v2 V 39 (2) (0)≤0:=by rw[hag];norm_num
 have hai:=hF.2.2.2.2.2.2.2.2.2.2 40 (2) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 40=true)] at hai
 have haj:(-300000:ℚ)*v2 V 40 (2) (0)≤0:=by rw[hai];norm_num
 have hak:=hF.2.2.2.2.2.2.2.2.2.2 37 (3) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 37=true)] at hak
 have hal:(60000:ℚ)*v2 V 37 (3) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) hak
 have ham:=hF.2.2.2.2.2.2.2.2.2.2 41 (3) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 41=true)] at ham
 have han:(-60000:ℚ)*v2 V 41 (3) (0)≤0:=by rw[ham];norm_num
 have hao:=hF.2.2.2.2.2.2.2.2.2.2 42 (3) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 42=true)] at hao
 have hap:(-60000:ℚ)*v2 V 42 (3) (0)≤0:=by rw[hao];norm_num
 have haq:=hF.2.2.2.2.2.2.2.2.2.2 38 (3) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 38=true)] at haq
 have har:(60000:ℚ)*v2 V 38 (3) (0)≤0:=by rw[haq];norm_num
 have has:=hF.2.2.2.2.2.2.2.2.2.2 39 (3) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 39=true)] at has
 have hat:(60000:ℚ)*v2 V 39 (3) (0)≤0:=by rw[has];norm_num
 have hau:=hF.2.2.2.2.2.2.2.2.2.2 40 (3) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 40=true)] at hau
 have hav:(60000:ℚ)*v2 V 40 (3) (0)≤0:=by rw[hau];norm_num
 have haw:=hF.2.2.2.2.2.2.2.2.2.2 37 (4) (0) (by rw[hn,hf,hu];decide)
 rw[if_neg (by decide:¬ v4 37=true)] at haw
 have hax:(60000:ℚ)*v2 V 37 (4) (0)≤0:=mul_nonpos_of_nonneg_of_nonpos (by norm_num) haw
 have hay:=hF.2.2.2.2.2.2.2.2.2.2 41 (4) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 41=true)] at hay
 have haz:(-45000:ℚ)*v2 V 41 (4) (0)≤0:=by rw[hay];norm_num
 have hba:=hF.2.2.2.2.2.2.2.2.2.2 42 (4) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 42=true)] at hba
 have hbb:(-30000:ℚ)*v2 V 42 (4) (0)≤0:=by rw[hba];norm_num
 have hbc:=hF.2.2.2.2.2.2.2.2.2.2 38 (4) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 38=true)] at hbc
 have hbd:(30000:ℚ)*v2 V 38 (4) (0)≤0:=by rw[hbc];norm_num
 have hbe:=hF.2.2.2.2.2.2.2.2.2.2 39 (4) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 39=true)] at hbe
 have hbf:(15000:ℚ)*v2 V 39 (4) (0)≤0:=by rw[hbe];norm_num
 have hbg:=hF.2.2.2.2.2.2.2.2.2.2 40 (4) (0) (by rw[hn,hf,hu];decide)
 rw[if_pos (by decide:v4 40=true)] at hbg
 have hbh:(15000:ℚ)*v2 V 40 (4) (0)≤0:=by rw[hbg];norm_num
 have hbi:(15000:ℚ)*((21:ℚ) / 128*V.T - ((zL 7 4).filter (fun p=>3≤ p.1)).foldl (fun acc p=>acc+V.Z 4 p.1 p.2) 0)≤0:=by rw[hT3];linarith [hC30]
 have hbj:(15000:ℚ)*((7:ℚ) / 128*V.T - ((zL 7 4).filter (fun p=>3≤ p.2)).foldl (fun acc p=>acc+V.Z 4 p.1 p.2) 0)≤0:=by rw[hT3];linarith [hC03]
 have hbk:(-5742:ℚ)*(V.T - (3:ℚ) / 21)≤0:=by rw[hT3];norm_num
 have hbl:(30000:ℚ)*((7:ℚ)*V.v 3 3 - (zL 7 3).foldl (fun acc p=>if p.1== 3 then acc+((7 - 1 - 3 - (if 2≤3+p.2 then 1 else 0):Nat):ℚ)*V.Z 3 p.1 p.2 else acc) 0)≤0:=by
  have hvb:=hF.2.2.2.2.2.2.2.2.2.1 3 (by rw[hn,hu];decide) (by rw[hn];decide) 3 (by rw[hn];decide)
  rw[hn] at hvb;have hs1:(3 - 2:ℕ)=1:=rfl;rw[hs1] at hvb;push_cast at hvb;linarith
 have hbo:(27070:ℚ)*v2 V 16 (0) (0)+(-3691:ℚ)*v2 V 17 (0) (0)+(117:ℚ)*v2 V 18 (0) (0)+(2461:ℚ)*v2 V 26 (-2) (0)+(4922:ℚ)*v2 V 26 (0) (0)+(2461:ℚ)*v2 V 26 (1) (0)+(39375:ℚ)*v2 V 27 (1) (0)+(2461:ℚ)*v2 V 26 (2) (0)+(2461:ℚ)*v2 V 26 (3) (0)+(8613:ℚ)*v2 V 28 (3) (0)+(2461:ℚ)*v2 V 30 (4) (0)+(2461:ℚ)*v2 V 26 (5) (0)+(2461:ℚ)*v2 V 28 (5) (0)+(4922:ℚ)*v2 V 22 (0) (0)+(1230:ℚ)*v2 V 32 (0) (0)+(8613:ℚ)*v2 V 34 (0) (0)+(39375:ℚ)*v2 V 35 (2) (0)+(352:ℚ)*v2 V 47 (0) (0)+(6152:ℚ)*v2 V 14 (0) (0)+(352:ℚ)*v2 V 15 (0) (0)+(60000:ℚ)*v2 V 36 (3) (0)+(-300000:ℚ)*v2 V 42 (2) (0)+(-300000:ℚ)*v2 V 38 (2) (0)+(-300000:ℚ)*v2 V 39 (2) (0)+(-300000:ℚ)*v2 V 40 (2) (0)+(60000:ℚ)*v2 V 37 (3) (0)+(-60000:ℚ)*v2 V 41 (3) (0)+(-60000:ℚ)*v2 V 42 (3) (0)+(60000:ℚ)*v2 V 38 (3) (0)+(60000:ℚ)*v2 V 39 (3) (0)+(60000:ℚ)*v2 V 40 (3) (0)+(60000:ℚ)*v2 V 37 (4) (0)+(-45000:ℚ)*v2 V 41 (4) (0)+(-30000:ℚ)*v2 V 42 (4) (0)+(30000:ℚ)*v2 V 38 (4) (0)+(15000:ℚ)*v2 V 39 (4) (0)+(15000:ℚ)*v2 V 40 (4) (0)+(15000:ℚ)*((21:ℚ) / 128*V.T - ((zL 7 4).filter (fun p=>3≤ p.1)).foldl (fun acc p=>acc+V.Z 4 p.1 p.2) 0)+(15000:ℚ)*((7:ℚ) / 128*V.T - ((zL 7 4).filter (fun p=>3≤ p.2)).foldl (fun acc p=>acc+V.Z 4 p.1 p.2) 0)+(-5742:ℚ)*(V.T - (3:ℚ) / 21)+(30000:ℚ)*((7:ℚ)*V.v 3 3 - (zL 7 3).foldl (fun acc p=>if p.1== 3 then acc+((7 - 1 - 3 - (if 2≤3+p.2 then 1 else 0):Nat):ℚ)*V.Z 3 p.1 p.2 else acc) 0)≤0:=by
  have hs:=add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (e) (g)) (j)) (l)) (o)) (r)) (t)) (w)) (z)) (hb)) (hd)) (hg)) (hi)) (hk)) (hm)) (hp)) (hr)) (hv)) (hx)) (hz)) (hab)) (had)) (haf)) (hah)) (haj)) (hal)) (han)) (hap)) (har)) (hat)) (hav)) (hax)) (haz)) (hbb)) (hbd)) (hbf)) (hbh)) (hbi)) (hbj)) (hbk)) (hbl);simpa only[add_zero,add_assoc] using hs
 have hbp:(27070:ℚ)*v2 V 16 (0) (0)+(-3691:ℚ)*v2 V 17 (0) (0)+(117:ℚ)*v2 V 18 (0) (0)+(2461:ℚ)*v2 V 26 (-2) (0)+(4922:ℚ)*v2 V 26 (0) (0)+(2461:ℚ)*v2 V 26 (1) (0)+(39375:ℚ)*v2 V 27 (1) (0)+(2461:ℚ)*v2 V 26 (2) (0)+(2461:ℚ)*v2 V 26 (3) (0)+(8613:ℚ)*v2 V 28 (3) (0)+(2461:ℚ)*v2 V 30 (4) (0)+(2461:ℚ)*v2 V 26 (5) (0)+(2461:ℚ)*v2 V 28 (5) (0)+(4922:ℚ)*v2 V 22 (0) (0)+(1230:ℚ)*v2 V 32 (0) (0)+(8613:ℚ)*v2 V 34 (0) (0)+(39375:ℚ)*v2 V 35 (2) (0)+(352:ℚ)*v2 V 47 (0) (0)+(6152:ℚ)*v2 V 14 (0) (0)+(352:ℚ)*v2 V 15 (0) (0)+(60000:ℚ)*v2 V 36 (3) (0)+(-300000:ℚ)*v2 V 42 (2) (0)+(-300000:ℚ)*v2 V 38 (2) (0)+(-300000:ℚ)*v2 V 39 (2) (0)+(-300000:ℚ)*v2 V 40 (2) (0)+(60000:ℚ)*v2 V 37 (3) (0)+(-60000:ℚ)*v2 V 41 (3) (0)+(-60000:ℚ)*v2 V 42 (3) (0)+(60000:ℚ)*v2 V 38 (3) (0)+(60000:ℚ)*v2 V 39 (3) (0)+(60000:ℚ)*v2 V 40 (3) (0)+(60000:ℚ)*v2 V 37 (4) (0)+(-45000:ℚ)*v2 V 41 (4) (0)+(-30000:ℚ)*v2 V 42 (4) (0)+(30000:ℚ)*v2 V 38 (4) (0)+(15000:ℚ)*v2 V 39 (4) (0)+(15000:ℚ)*v2 V 40 (4) (0)+(15000:ℚ)*((21:ℚ) / 128*V.T - ((zL 7 4).filter (fun p=>3≤ p.1)).foldl (fun acc p=>acc+V.Z 4 p.1 p.2) 0)+(15000:ℚ)*((7:ℚ) / 128*V.T - ((zL 7 4).filter (fun p=>3≤ p.2)).foldl (fun acc p=>acc+V.Z 4 p.1 p.2) 0)+(-5742:ℚ)*(V.T - (3:ℚ) / 21)+(30000:ℚ)*((7:ℚ)*V.v 3 3 - (zL 7 3).foldl (fun acc p=>if p.1== 3 then acc+((7 - 1 - 3 - (if 2≤3+p.2 then 1 else 0):Nat):ℚ)*V.Z 3 p.1 p.2 else acc) 0)=(12305:ℚ)*V.p (-1) (-2)+(12304:ℚ)*V.p (-1) (0)+((669369:ℚ) / 64)*V.p (-1) (1)+((157505:ℚ) / 16)*V.p (-1) (2)+(1:ℚ)*V.p (-1) (3)+(1:ℚ)*V.p (-1) (4)+(3:ℚ)*V.p (-1) (5)+((-5:ℚ) / 4)*V.p (0) (0)+((-1:ℚ) / 4)*V.p (0) (1)+((78745:ℚ) / 16)*V.p (1) (0)+((9:ℚ) / 16)*V.p (1) (1)+((1:ℚ) / 2)*V.p (1) (2)+((9:ℚ) / 16)*V.p (1) (3)+((73:ℚ) / 16)*V.p (1) (4)+((-55:ℚ) / 16)*V.p (2) (-2)+((118057:ℚ) / 16)*V.p (2) (0)+((5:ℚ) / 16)*V.T+(1:ℚ)*V.x (-1) (-2) 1 2+(1:ℚ)*V.x (-1) (-2) 2 2+(2:ℚ)*V.x (-1) (0) 0 2+(39377:ℚ)*V.x (-1) (0) 1 2+(39377:ℚ)*V.x (-1) (0) 2 2+(1:ℚ)*V.x (-1) (1) 0 2+(1:ℚ)*V.x (-1) (1) 1 2+(1:ℚ)*V.x (-1) (1) 2 2+(1:ℚ)*V.x (-1) (2) 0 2+(1:ℚ)*V.x (-1) (2) 1 2+(1:ℚ)*V.x (-1) (2) 2 2+(1:ℚ)*V.x (-1) (3) 1 2+(1:ℚ)*V.x (-1) (3) 2 2+(1:ℚ)*V.x (-1) (4) 1 2+(1:ℚ)*V.x (-1) (4) 2 2+(1:ℚ)*V.x (-1) (5) 1 2+(1:ℚ)*V.x (-1) (5) 2 2+(2:ℚ)*V.x (0) (0) 0 2+(39377:ℚ)*V.x (0) (0) 1 2+(39377:ℚ)*V.x (0) (0) 2 2+(-15:ℚ)*V.x (0) (1) 1 2+(-15:ℚ)*V.x (0) (1) 2 2+(-60000:ℚ)*V.rho+(60000:ℚ)*V.Z 3 0 3+(180000:ℚ)*V.Z 3 0 4+(360000:ℚ)*V.Z 3 0 5+(600000:ℚ)*V.Z 3 0 6+(900000:ℚ)*V.Z 3 0 7+(60000:ℚ)*V.Z 3 1 2+(180000:ℚ)*V.Z 3 1 3+(360000:ℚ)*V.Z 3 1 4+(600000:ℚ)*V.Z 3 1 5+(900000:ℚ)*V.Z 3 1 6+(60000:ℚ)*V.Z 3 2 1+(180000:ℚ)*V.Z 3 2 2+(360000:ℚ)*V.Z 3 2 3+(600000:ℚ)*V.Z 3 2 4+(900000:ℚ)*V.Z 3 2 5+(120000:ℚ)*V.Z 3 3 1+(300000:ℚ)*V.Z 3 3 2+(540000:ℚ)*V.Z 3 3 3+(840000:ℚ)*V.Z 3 3 4+(180000:ℚ)*V.Z 3 4 0+(360000:ℚ)*V.Z 3 4 1+(600000:ℚ)*V.Z 3 4 2+(900000:ℚ)*V.Z 3 4 3+(360000:ℚ)*V.Z 3 5 0+(600000:ℚ)*V.Z 3 5 1+(900000:ℚ)*V.Z 3 5 2+(30000:ℚ)*V.Z 4 0 1+(15000:ℚ)*V.Z 4 0 2+(15000:ℚ)*V.Z 4 0 4+(45000:ℚ)*V.Z 4 0 5+(90000:ℚ)*V.Z 4 0 6+(150000:ℚ)*V.Z 4 0 7+(15000:ℚ)*V.Z 4 1 0+(30000:ℚ)*V.Z 4 1 4+(75000:ℚ)*V.Z 4 1 5+(135000:ℚ)*V.Z 4 1 6+(15000:ℚ)*V.Z 4 2 2+(30000:ℚ)*V.Z 4 2 3+(75000:ℚ)*V.Z 4 2 4+(135000:ℚ)*V.Z 4 2 5+(15000:ℚ)*V.Z 4 3 1+(45000:ℚ)*V.Z 4 3 2+(75000:ℚ)*V.Z 4 3 3+(135000:ℚ)*V.Z 4 3 4+(45000:ℚ)*V.Z 4 4 0+(75000:ℚ)*V.Z 4 4 1+(120000:ℚ)*V.Z 4 4 2+(165000:ℚ)*V.Z 4 4 3+(210000:ℚ)*V.v 3 3+(- ((-6680683:ℚ) / 112)):=by
  simp only[v2,hn,Int.toNat_natCast,show (Int.ofNat 2).toNat=2 from rfl,show (Int.ofNat 3).toNat=3 from rfl,show (Int.ofNat 4).toNat=4 from rfl,show ((Int.ofNat 2).toNat:ℚ)=2 from rfl,show ((Int.ofNat 3).toNat:ℚ)=3 from rfl,show ((Int.ofNat 4).toNat:ℚ)=4 from rfl,nco,show (2:Int).toNat=2 from rfl,show (3:Int).toNat=3 from rfl,show (4:Int).toNat=4 from rfl,a,b,c,vc,vp,medD,mN,vA,vC,vw,vE,vI,vn,v5,iComb,vu,vD,List.foldl_cons,List.foldl_nil,List.filter_cons,List.filter_nil,qmc,List.map_nil,List.range,List.range.loop,List.append_cons,List.append_nil,Nat.choose,beq_iff_eq,decide_true,decide_false,itt,itf,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.true_or,Bool.false_or,Bool.or_true,Bool.or_false,Bool.not_true,Bool.not_false];simp (config:={zeta:=true}) only [Int.toNat];norm_num;ring
 have hbq:(0:ℚ)≤(12305:ℚ)*V.p (-1) (-2):=mul_nonneg (by norm_num) (hF.1 (-1) (-2)).1
 have hbr:(0:ℚ)≤(12304:ℚ)*V.p (-1) (0):=mul_nonneg (by norm_num) (hF.1 (-1) (0)).1
 have hbs:(0:ℚ)≤((669369:ℚ) / 64)*V.p (-1) (1):=mul_nonneg (by norm_num) (hF.1 (-1) (1)).1
 have hbt:(0:ℚ)≤((157505:ℚ) / 16)*V.p (-1) (2):=mul_nonneg (by norm_num) (hF.1 (-1) (2)).1
 have hbu:(0:ℚ)≤(1:ℚ)*V.p (-1) (3):=mul_nonneg (by norm_num) (hF.1 (-1) (3)).1
 have hbv:(0:ℚ)≤(1:ℚ)*V.p (-1) (4):=mul_nonneg (by norm_num) (hF.1 (-1) (4)).1
 have hbw:(0:ℚ)≤(3:ℚ)*V.p (-1) (5):=mul_nonneg (by norm_num) (hF.1 (-1) (5)).1
 have hbx:((-5:ℚ) / 4)≤((-5:ℚ) / 4)*V.p (0) (0):=by have h1:=(hF.1 (0) (0)).2;linarith
 have hby:((-1:ℚ) / 4)≤((-1:ℚ) / 4)*V.p (0) (1):=by have h1:=(hF.1 (0) (1)).2;linarith
 have hbz:(0:ℚ)≤((78745:ℚ) / 16)*V.p (1) (0):=mul_nonneg (by norm_num) (hF.1 (1) (0)).1
 have hca:(0:ℚ)≤((9:ℚ) / 16)*V.p (1) (1):=mul_nonneg (by norm_num) (hF.1 (1) (1)).1
 have hcb:(0:ℚ)≤((1:ℚ) / 2)*V.p (1) (2):=mul_nonneg (by norm_num) (hF.1 (1) (2)).1
 have hcc:(0:ℚ)≤((9:ℚ) / 16)*V.p (1) (3):=mul_nonneg (by norm_num) (hF.1 (1) (3)).1
 have hcd:(0:ℚ)≤((73:ℚ) / 16)*V.p (1) (4):=mul_nonneg (by norm_num) (hF.1 (1) (4)).1
 have hce:((-55:ℚ) / 16)≤((-55:ℚ) / 16)*V.p (2) (-2):=by have h1:=(hF.1 (2) (-2)).2;linarith
 have hcf:(0:ℚ)≤((118057:ℚ) / 16)*V.p (2) (0):=mul_nonneg (by norm_num) (hF.1 (2) (0)).1
 have hcg:(0:ℚ)≤((5:ℚ) / 16)*V.T:=mul_nonneg (by norm_num) hF.2.1.1
 have hch:(0:ℚ)≤(1:ℚ)*V.x (-1) (-2) 1 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (-2) 1 2).1
 have hci:(0:ℚ)≤(1:ℚ)*V.x (-1) (-2) 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (-2) 2 2).1
 have hcj:(0:ℚ)≤(2:ℚ)*V.x (-1) (0) 0 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (0) 0 2).1
 have hck:(0:ℚ)≤(39377:ℚ)*V.x (-1) (0) 1 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (0) 1 2).1
 have hcl:(0:ℚ)≤(39377:ℚ)*V.x (-1) (0) 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (0) 2 2).1
 have hcm:(0:ℚ)≤(1:ℚ)*V.x (-1) (1) 0 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (1) 0 2).1
 have hco:(0:ℚ)≤(1:ℚ)*V.x (-1) (1) 1 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (1) 1 2).1
 have hcp:(0:ℚ)≤(1:ℚ)*V.x (-1) (1) 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (1) 2 2).1
 have hcq:(0:ℚ)≤(1:ℚ)*V.x (-1) (2) 0 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (2) 0 2).1
 have hcr:(0:ℚ)≤(1:ℚ)*V.x (-1) (2) 1 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (2) 1 2).1
 have hcs:(0:ℚ)≤(1:ℚ)*V.x (-1) (2) 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (2) 2 2).1
 have hct:(0:ℚ)≤(1:ℚ)*V.x (-1) (3) 1 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (3) 1 2).1
 have hcu:(0:ℚ)≤(1:ℚ)*V.x (-1) (3) 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (3) 2 2).1
 have hcv:(0:ℚ)≤(1:ℚ)*V.x (-1) (4) 1 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (4) 1 2).1
 have hcw:(0:ℚ)≤(1:ℚ)*V.x (-1) (4) 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (4) 2 2).1
 have hcx:(0:ℚ)≤(1:ℚ)*V.x (-1) (5) 1 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (5) 1 2).1
 have hcy:(0:ℚ)≤(1:ℚ)*V.x (-1) (5) 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (-1) (5) 2 2).1
 have hcz:(0:ℚ)≤(2:ℚ)*V.x (0) (0) 0 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (0) (0) 0 2).1
 have hda:(0:ℚ)≤(39377:ℚ)*V.x (0) (0) 1 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (0) (0) 1 2).1
 have hdb:(0:ℚ)≤(39377:ℚ)*V.x (0) (0) 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.1 (0) (0) 2 2).1
 have hdc:(-15:ℚ)≤(-15:ℚ)*V.x (0) (1) 1 2:=by have h1:=(hF.2.2.2.1 (0) (1) 1 2).2;linarith
 have hdd:(-15:ℚ)≤(-15:ℚ)*V.x (0) (1) 2 2:=by have h1:=(hF.2.2.2.1 (0) (1) 2 2).2;linarith
 have hde:((-238125:ℚ) / 4)≤(-60000:ℚ)*V.rho:=by have h1:=hF.2.2.2.2.1.2;rw[hn] at h1;norm_num [mN] at h1;linarith
 have hdf:(0:ℚ)≤(60000:ℚ)*V.Z 3 0 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 0 3)
 have hdg:(0:ℚ)≤(180000:ℚ)*V.Z 3 0 4:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 0 4)
 have hdh:(0:ℚ)≤(360000:ℚ)*V.Z 3 0 5:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 0 5)
 have hdi:(0:ℚ)≤(600000:ℚ)*V.Z 3 0 6:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 0 6)
 have hdj:(0:ℚ)≤(900000:ℚ)*V.Z 3 0 7:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 0 7)
 have hdk:(0:ℚ)≤(60000:ℚ)*V.Z 3 1 2:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 1 2)
 have hdl:(0:ℚ)≤(180000:ℚ)*V.Z 3 1 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 1 3)
 have hdm:(0:ℚ)≤(360000:ℚ)*V.Z 3 1 4:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 1 4)
 have hdn:(0:ℚ)≤(600000:ℚ)*V.Z 3 1 5:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 1 5)
 have hdo:(0:ℚ)≤(900000:ℚ)*V.Z 3 1 6:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 1 6)
 have hdp:(0:ℚ)≤(60000:ℚ)*V.Z 3 2 1:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 2 1)
 have hdq:(0:ℚ)≤(180000:ℚ)*V.Z 3 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 2 2)
 have hdr:(0:ℚ)≤(360000:ℚ)*V.Z 3 2 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 2 3)
 have hds:(0:ℚ)≤(600000:ℚ)*V.Z 3 2 4:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 2 4)
 have hdt:(0:ℚ)≤(900000:ℚ)*V.Z 3 2 5:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 2 5)
 have hdu:(0:ℚ)≤(120000:ℚ)*V.Z 3 3 1:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 3 1)
 have hdv:(0:ℚ)≤(300000:ℚ)*V.Z 3 3 2:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 3 2)
 have hdw:(0:ℚ)≤(540000:ℚ)*V.Z 3 3 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 3 3)
 have hdx:(0:ℚ)≤(840000:ℚ)*V.Z 3 3 4:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 3 4)
 have hdy:(0:ℚ)≤(180000:ℚ)*V.Z 3 4 0:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 4 0)
 have hdz:(0:ℚ)≤(360000:ℚ)*V.Z 3 4 1:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 4 1)
 have hea:(0:ℚ)≤(600000:ℚ)*V.Z 3 4 2:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 4 2)
 have heb:(0:ℚ)≤(900000:ℚ)*V.Z 3 4 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 4 3)
 have hec:(0:ℚ)≤(360000:ℚ)*V.Z 3 5 0:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 5 0)
 have hed:(0:ℚ)≤(600000:ℚ)*V.Z 3 5 1:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 5 1)
 have hee:(0:ℚ)≤(900000:ℚ)*V.Z 3 5 2:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 3 5 2)
 have hef:(0:ℚ)≤(30000:ℚ)*V.Z 4 0 1:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 0 1)
 have heg:(0:ℚ)≤(15000:ℚ)*V.Z 4 0 2:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 0 2)
 have heh:(0:ℚ)≤(15000:ℚ)*V.Z 4 0 4:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 0 4)
 have hei:(0:ℚ)≤(45000:ℚ)*V.Z 4 0 5:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 0 5)
 have hej:(0:ℚ)≤(90000:ℚ)*V.Z 4 0 6:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 0 6)
 have hek:(0:ℚ)≤(150000:ℚ)*V.Z 4 0 7:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 0 7)
 have hel:(0:ℚ)≤(15000:ℚ)*V.Z 4 1 0:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 1 0)
 have hem:(0:ℚ)≤(30000:ℚ)*V.Z 4 1 4:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 1 4)
 have hen:(0:ℚ)≤(75000:ℚ)*V.Z 4 1 5:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 1 5)
 have heo:(0:ℚ)≤(135000:ℚ)*V.Z 4 1 6:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 1 6)
 have hep:(0:ℚ)≤(15000:ℚ)*V.Z 4 2 2:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 2 2)
 have heq:(0:ℚ)≤(30000:ℚ)*V.Z 4 2 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 2 3)
 have her:(0:ℚ)≤(75000:ℚ)*V.Z 4 2 4:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 2 4)
 have hes:(0:ℚ)≤(135000:ℚ)*V.Z 4 2 5:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 2 5)
 have het:(0:ℚ)≤(15000:ℚ)*V.Z 4 3 1:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 3 1)
 have heu:(0:ℚ)≤(45000:ℚ)*V.Z 4 3 2:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 3 2)
 have hev:(0:ℚ)≤(75000:ℚ)*V.Z 4 3 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 3 3)
 have hew:(0:ℚ)≤(135000:ℚ)*V.Z 4 3 4:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 3 4)
 have hex:(0:ℚ)≤(45000:ℚ)*V.Z 4 4 0:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 4 0)
 have hey:(0:ℚ)≤(75000:ℚ)*V.Z 4 4 1:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 4 1)
 have hez:(0:ℚ)≤(120000:ℚ)*V.Z 4 4 2:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 4 2)
 have hfa:(0:ℚ)≤(165000:ℚ)*V.Z 4 4 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.1 4 4 3)
 have hfb:(0:ℚ)≤(210000:ℚ)*V.v 3 3:=mul_nonneg (by norm_num) (hF.2.2.2.2.2.2.2.1 3 3)
 have hfc:=add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (hbq) (hbr)) (hbs)) (hbt)) (hbu)) (hbv)) (hbw)) (hbx)) (hby)) (hbz)) (hca)) (hcb)) (hcc)) (hcd)) (hce)) (hcf)) (hcg)) (hch)) (hci)) (hcj)) (hck)) (hcl)) (hcm)) (hco)) (hcp)) (hcq)) (hcr)) (hcs)) (hct)) (hcu)) (hcv)) (hcw)) (hcx)) (hcy)) (hcz)) (hda)) (hdb)) (hdc)) (hdd)) (hde)) (hdf)) (hdg)) (hdh)) (hdi)) (hdj)) (hdk)) (hdl)) (hdm)) (hdn)) (hdo)) (hdp)) (hdq)) (hdr)) (hds)) (hdt)) (hdu)) (hdv)) (hdw)) (hdx)) (hdy)) (hdz)) (hea)) (heb)) (hec)) (hed)) (hee)) (hef)) (heg)) (heh)) (hei)) (hej)) (hek)) (hel)) (hem)) (hen)) (heo)) (hep)) (heq)) (her)) (hes)) (het)) (heu)) (hev)) (hew)) (hex)) (hey)) (hez)) (hfa)) (hfb)
 have hfd:((-953059:ℚ) / 16)≤(12305:ℚ)*V.p (-1) (-2)+(12304:ℚ)*V.p (-1) (0)+((669369:ℚ) / 64)*V.p (-1) (1)+((157505:ℚ) / 16)*V.p (-1) (2)+(1:ℚ)*V.p (-1) (3)+(1:ℚ)*V.p (-1) (4)+(3:ℚ)*V.p (-1) (5)+((-5:ℚ) / 4)*V.p (0) (0)+((-1:ℚ) / 4)*V.p (0) (1)+((78745:ℚ) / 16)*V.p (1) (0)+((9:ℚ) / 16)*V.p (1) (1)+((1:ℚ) / 2)*V.p (1) (2)+((9:ℚ) / 16)*V.p (1) (3)+((73:ℚ) / 16)*V.p (1) (4)+((-55:ℚ) / 16)*V.p (2) (-2)+((118057:ℚ) / 16)*V.p (2) (0)+((5:ℚ) / 16)*V.T+(1:ℚ)*V.x (-1) (-2) 1 2+(1:ℚ)*V.x (-1) (-2) 2 2+(2:ℚ)*V.x (-1) (0) 0 2+(39377:ℚ)*V.x (-1) (0) 1 2+(39377:ℚ)*V.x (-1) (0) 2 2+(1:ℚ)*V.x (-1) (1) 0 2+(1:ℚ)*V.x (-1) (1) 1 2+(1:ℚ)*V.x (-1) (1) 2 2+(1:ℚ)*V.x (-1) (2) 0 2+(1:ℚ)*V.x (-1) (2) 1 2+(1:ℚ)*V.x (-1) (2) 2 2+(1:ℚ)*V.x (-1) (3) 1 2+(1:ℚ)*V.x (-1) (3) 2 2+(1:ℚ)*V.x (-1) (4) 1 2+(1:ℚ)*V.x (-1) (4) 2 2+(1:ℚ)*V.x (-1) (5) 1 2+(1:ℚ)*V.x (-1) (5) 2 2+(2:ℚ)*V.x (0) (0) 0 2+(39377:ℚ)*V.x (0) (0) 1 2+(39377:ℚ)*V.x (0) (0) 2 2+(-15:ℚ)*V.x (0) (1) 1 2+(-15:ℚ)*V.x (0) (1) 2 2+(-60000:ℚ)*V.rho+(60000:ℚ)*V.Z 3 0 3+(180000:ℚ)*V.Z 3 0 4+(360000:ℚ)*V.Z 3 0 5+(600000:ℚ)*V.Z 3 0 6+(900000:ℚ)*V.Z 3 0 7+(60000:ℚ)*V.Z 3 1 2+(180000:ℚ)*V.Z 3 1 3+(360000:ℚ)*V.Z 3 1 4+(600000:ℚ)*V.Z 3 1 5+(900000:ℚ)*V.Z 3 1 6+(60000:ℚ)*V.Z 3 2 1+(180000:ℚ)*V.Z 3 2 2+(360000:ℚ)*V.Z 3 2 3+(600000:ℚ)*V.Z 3 2 4+(900000:ℚ)*V.Z 3 2 5+(120000:ℚ)*V.Z 3 3 1+(300000:ℚ)*V.Z 3 3 2+(540000:ℚ)*V.Z 3 3 3+(840000:ℚ)*V.Z 3 3 4+(180000:ℚ)*V.Z 3 4 0+(360000:ℚ)*V.Z 3 4 1+(600000:ℚ)*V.Z 3 4 2+(900000:ℚ)*V.Z 3 4 3+(360000:ℚ)*V.Z 3 5 0+(600000:ℚ)*V.Z 3 5 1+(900000:ℚ)*V.Z 3 5 2+(30000:ℚ)*V.Z 4 0 1+(15000:ℚ)*V.Z 4 0 2+(15000:ℚ)*V.Z 4 0 4+(45000:ℚ)*V.Z 4 0 5+(90000:ℚ)*V.Z 4 0 6+(150000:ℚ)*V.Z 4 0 7+(15000:ℚ)*V.Z 4 1 0+(30000:ℚ)*V.Z 4 1 4+(75000:ℚ)*V.Z 4 1 5+(135000:ℚ)*V.Z 4 1 6+(15000:ℚ)*V.Z 4 2 2+(30000:ℚ)*V.Z 4 2 3+(75000:ℚ)*V.Z 4 2 4+(135000:ℚ)*V.Z 4 2 5+(15000:ℚ)*V.Z 4 3 1+(45000:ℚ)*V.Z 4 3 2+(75000:ℚ)*V.Z 4 3 3+(135000:ℚ)*V.Z 4 3 4+(45000:ℚ)*V.Z 4 4 0+(75000:ℚ)*V.Z 4 4 1+(120000:ℚ)*V.Z 4 4 2+(165000:ℚ)*V.Z 4 4 3+(210000:ℚ)*V.v 3 3:=by
  have hcn:((0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+((-5:ℚ) / 4)+((-1:ℚ) / 4)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+((-55:ℚ) / 16)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(-15:ℚ)+(-15:ℚ)+((-238125:ℚ) / 4)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ))=((-953059:ℚ) / 16):=by norm_num
  rw[← hcn];simpa only[add_assoc] using hfc
 have h1:(12305:ℚ)*V.p (-1) (-2)+(12304:ℚ)*V.p (-1) (0)+((669369:ℚ) / 64)*V.p (-1) (1)+((157505:ℚ) / 16)*V.p (-1) (2)+(1:ℚ)*V.p (-1) (3)+(1:ℚ)*V.p (-1) (4)+(3:ℚ)*V.p (-1) (5)+((-5:ℚ) / 4)*V.p (0) (0)+((-1:ℚ) / 4)*V.p (0) (1)+((78745:ℚ) / 16)*V.p (1) (0)+((9:ℚ) / 16)*V.p (1) (1)+((1:ℚ) / 2)*V.p (1) (2)+((9:ℚ) / 16)*V.p (1) (3)+((73:ℚ) / 16)*V.p (1) (4)+((-55:ℚ) / 16)*V.p (2) (-2)+((118057:ℚ) / 16)*V.p (2) (0)+((5:ℚ) / 16)*V.T+(1:ℚ)*V.x (-1) (-2) 1 2+(1:ℚ)*V.x (-1) (-2) 2 2+(2:ℚ)*V.x (-1) (0) 0 2+(39377:ℚ)*V.x (-1) (0) 1 2+(39377:ℚ)*V.x (-1) (0) 2 2+(1:ℚ)*V.x (-1) (1) 0 2+(1:ℚ)*V.x (-1) (1) 1 2+(1:ℚ)*V.x (-1) (1) 2 2+(1:ℚ)*V.x (-1) (2) 0 2+(1:ℚ)*V.x (-1) (2) 1 2+(1:ℚ)*V.x (-1) (2) 2 2+(1:ℚ)*V.x (-1) (3) 1 2+(1:ℚ)*V.x (-1) (3) 2 2+(1:ℚ)*V.x (-1) (4) 1 2+(1:ℚ)*V.x (-1) (4) 2 2+(1:ℚ)*V.x (-1) (5) 1 2+(1:ℚ)*V.x (-1) (5) 2 2+(2:ℚ)*V.x (0) (0) 0 2+(39377:ℚ)*V.x (0) (0) 1 2+(39377:ℚ)*V.x (0) (0) 2 2+(-15:ℚ)*V.x (0) (1) 1 2+(-15:ℚ)*V.x (0) (1) 2 2+(-60000:ℚ)*V.rho+(60000:ℚ)*V.Z 3 0 3+(180000:ℚ)*V.Z 3 0 4+(360000:ℚ)*V.Z 3 0 5+(600000:ℚ)*V.Z 3 0 6+(900000:ℚ)*V.Z 3 0 7+(60000:ℚ)*V.Z 3 1 2+(180000:ℚ)*V.Z 3 1 3+(360000:ℚ)*V.Z 3 1 4+(600000:ℚ)*V.Z 3 1 5+(900000:ℚ)*V.Z 3 1 6+(60000:ℚ)*V.Z 3 2 1+(180000:ℚ)*V.Z 3 2 2+(360000:ℚ)*V.Z 3 2 3+(600000:ℚ)*V.Z 3 2 4+(900000:ℚ)*V.Z 3 2 5+(120000:ℚ)*V.Z 3 3 1+(300000:ℚ)*V.Z 3 3 2+(540000:ℚ)*V.Z 3 3 3+(840000:ℚ)*V.Z 3 3 4+(180000:ℚ)*V.Z 3 4 0+(360000:ℚ)*V.Z 3 4 1+(600000:ℚ)*V.Z 3 4 2+(900000:ℚ)*V.Z 3 4 3+(360000:ℚ)*V.Z 3 5 0+(600000:ℚ)*V.Z 3 5 1+(900000:ℚ)*V.Z 3 5 2+(30000:ℚ)*V.Z 4 0 1+(15000:ℚ)*V.Z 4 0 2+(15000:ℚ)*V.Z 4 0 4+(45000:ℚ)*V.Z 4 0 5+(90000:ℚ)*V.Z 4 0 6+(150000:ℚ)*V.Z 4 0 7+(15000:ℚ)*V.Z 4 1 0+(30000:ℚ)*V.Z 4 1 4+(75000:ℚ)*V.Z 4 1 5+(135000:ℚ)*V.Z 4 1 6+(15000:ℚ)*V.Z 4 2 2+(30000:ℚ)*V.Z 4 2 3+(75000:ℚ)*V.Z 4 2 4+(135000:ℚ)*V.Z 4 2 5+(15000:ℚ)*V.Z 4 3 1+(45000:ℚ)*V.Z 4 3 2+(75000:ℚ)*V.Z 4 3 3+(135000:ℚ)*V.Z 4 3 4+(45000:ℚ)*V.Z 4 4 0+(75000:ℚ)*V.Z 4 4 1+(120000:ℚ)*V.Z 4 4 2+(165000:ℚ)*V.Z 4 4 3+(210000:ℚ)*V.v 3 3+(- ((-6680683:ℚ) / 112))≤0:=hbp ▸ hbo;have h2:=add_le_add hfd (le_refl (- ((-6680683:ℚ) / 112)))
 have hpos:=lt_of_lt_of_le (by norm_num:(0:ℚ)<((4635:ℚ) / 56)) (le_trans (le_of_eq (by norm_num)) h2)
 exact not_lt_of_ge h1 hpos
theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R3_H3_R1_H4_R1_H1_R1.H3 :=
by
  intro hss M _ A hA hinj hM128 hno4 hn d K h N P f e m q o V B k hd6 hCore hC7
  have : Fact (∀{N},0<N→∀{A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→let S:=Finset (ZMod N);∀{F:Finset (S×S)},(∀ r∈F,r.1∪r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→0<#(r.1∩s.2)∧0<#(s.1∩r.2))→let t (r:S×S):=#r.1+#r.2;let w r:=(1:ℚ)/2^t r;let k:=#(F.filter fun r=>#r.1=2);let Q:=∑ r∈F,w r;((∀ r∈F,0<t r)→∑ r∈F,(1:ℚ)/(t r).choose #r.1≤1)∧∀ d,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→Q<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→k≤3∧Q≤67/256∧Q+(3/512:ℚ)*k≤137/512)∧((∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧Q≤9/32)) := ⟨hss⟩
  have hno4' : nD A := fun c x hx ⟨h2, h4, h8, hne4, hne8⟩ => by
    have h2A : 2 * x - c ∈ A := (Finset.mem_filter.mp h2).1
    have h4A : 4 * x - 3 * c ∈ A := (Finset.mem_filter.mp h4).1
    rcases hno4 c x (Finset.mem_filter.mp hx).1 h2A h4A h8 with h | h
    · exact hne4 h
    · exact hne8 h
  have hM : M < 2 ^ #A := by simpa [hn] using hM128
  let T : ℕ := (K 5).sum fun c => #((d c).filter fun b => 2 * b - c ∈ d c ∧ 4 * b - 3 * c ∈ d c ∧ 4 * b - 3 * c ≠ b)
  let Z : Finset (ZMod M) := Finset.univ.filter fun z => ∃ mw : ZMod M → ℕ, (∀ w ∉ A, mw w = 0) ∧ ∑ w ∈ A, mw w = 4 ∧ (∃ b ∈ A, 2 ≤ mw b) ∧ ∑ w ∈ A, (mw w : ZMod M) * w = z
  let x : ZMod M → ℕ := fun z => #(A.filter fun u => ∃ W ∈ (A.erase u).powersetCard 2, 2 * u + ∑ w ∈ W, w = z)
  let y : ZMod M → ℕ := fun z => #(A.filter fun u => ∃ W ∈ A.powersetCard 2, u ∈ W ∧ 2 * u + ∑ w ∈ W, w = z)
  have hch : ∀ {α : Type _} {s t : Finset α} (_ : s = t) (hs : s.Nonempty) (ht : t.Nonempty), Classical.choose hs = Classical.choose ht := fun h _ _ => by subst h; rfl
  have hd_eq : ∀ c, dom A c = d c := fun c => Finset.ext fun x => by simp only [dom, d, Finset.mem_filter]
  have hh_eq : ∀ b a, oA A b a = h b a := fun b a => Finset.ext fun u => by simp only [oA, h, Finset.mem_filter]
  have hf_eq : ∀ b a, fE A b a = f b a := fun b a => Finset.ext fun r => by simp [P, fE, f]
  have hO_eq : ∀ s j, oP A s j = o s j := fun s j => by
    unfold oP; refine Finset.filter_congr fun p _ => ?_
    have hmt : mT A p.1 p.2 = m p.1 p.2 := by
      have hm_eq : mE A p.1 p.2 = (f p.1 p.2).filter fun r => #r.1 = 1 := by
        unfold mE; exact Finset.ext fun r => by simp only [f, Finset.mem_filter, hf_eq]
      unfold mT; dsimp only [m]
      by_cases hp : (mE A p.1 p.2).Nonempty
      · have hp' := hm_eq ▸ hp; rw [dif_pos hp, dif_pos hp', hch hm_eq hp hp']; unfold eT; dsimp only [e]
        by_cases hb : p.1 ∈ (Classical.choose hp').1 <;> by_cases ha : p.2 ∈ (Classical.choose hp').2 <;> simp [hb, ha]
      · rw [dif_neg hp, dif_neg (by rwa [← hm_eq])]
    rw [hmt, show pJ A p.1 p.2 = q p.1 p.2 by unfold pJ; dsimp only [q]; rw [hh_eq, hh_eq], hh_eq]
  have hK_eq : ∀ k, (Finset.univ : Finset (ZMod M)).filter (fun c => #(dom A c) = k) = K k :=
    fun k => Finset.ext fun c => by simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, hd_eq]
  have hT_eq : tS A = T := by
    unfold tS; refine Finset.sum_congr (hK_eq 5) fun c hc => ?_
    have h4 : 4 ≤ #(dom A c) := by rw [hd_eq]; have := (Finset.mem_filter.mp hc).2; omega
    refine congrArg Finset.card (by
      rw [← hd_eq c]; refine Finset.filter_congr fun b hb => ⟨fun ht => ?_, fun ⟨h1, h2, h4ne⟩ => ?_⟩
      · have h2 : 4 * b - 3 * c = sM c (sM c b) := by unfold sM; ring
        have h8 : 8 * b - 7 * c = b := by have := ht.2.2.2; unfold sM at this; linear_combination this
        refine ⟨(hd_eq c) ▸ ht.2.1, (hd_eq c) ▸ (h2 ▸ ht.2.2.1), fun h4eq => dC hA hinj (by omega) ((by linear_combination h8 - 2 * h4eq : b = c) ▸ (Finset.mem_filter.mp hb).1)⟩
      · have h2' : sM c (sM c b) ∈ dom A c := by rwa [show sM c (sM c b) = 4 * b - 3 * c by unfold sM; ring, hd_eq c]
        exact ⟨hb, (hd_eq c).symm ▸ h1, h2', by
          by_contra hne; have h8e : 8 * b - 7 * c = sM c (sM c (sM c b)) := by unfold sM; ring
          exact hno4' c b hb ⟨(hd_eq c).symm ▸ h1, by rwa [show 4 * b - 3 * c = sM c (sM c b) by unfold sM; ring], h8e ▸ (Finset.mem_filter.mp h2').2, h4ne, fun h' => hne (h8e.symm.trans h')⟩⟩)
  have heq_f : ∀ p q, (hX A p q).filter (fun r => eT p q r = 0) = (f p q).filter (fun r => 2 ≤ #r.1 ∧ e p q r = 0) :=
    fun p q => Finset.ext fun r => by
      simp only [P, hX, eT, f, e, Finset.mem_filter, Finset.product_eq_sprod, fE]
      by_cases h1 : p ∈ r.1 <;> by_cases h2 : q ∈ r.2 <;> simp [h1, h2] <;> tauto
  have hP_eq : ∀ s z, pL A s z = A.filter fun u => ∃ W ∈ (A.erase u).powersetCard (s - 2), 2 * u + ∑ x ∈ W, x = z := fun _ _ => by ext; simp only [pL, Finset.mem_filter]
  have hY_eq : ∀ s z, tL A s z = A.filter fun u => ∃ W ∈ A.powersetCard (s - 2), u ∈ W ∧ 2 * u + ∑ x ∈ W, x = z := fun _ _ => by ext; simp only [tL, Finset.mem_filter]
  have hd6' : ∀ c : ZMod M, #(dom A c) ≤ 6 := fun c => by rw [hd_eq]; exact hd6 c
  rcases hCore with ⟨hT3k, hV4, hB3, hV5, hB4, hK6, hK5, hTB2, hB2V2, hE9, hK4, hE11⟩
  dsimp only [B, V, k] at hT3k hV4 hB3 hV5 hB4 hK6 hK5 hTB2 hB2V2 hE9 hK4 hE11
  have hT_eq' : ((K 5).sum fun c => #((d c).filter fun b => 2 * b - c ∈ d c ∧ 4 * b - 3 * c ∈ d c ∧ 4 * b - 3 * c ≠ b)) = tS A := hT_eq.symm
  simp only [hT_eq'] at hT3k hTB2 hB2V2 hE9 hK4
  simp only [← hO_eq, ← hK_eq, ← heq_f] at hT3k hV4 hB3 hV5 hB4 hK6 hK5 hTB2 hB2V2 hE9 hK4 hE11
  have hE : let c4 := (Finset.univ : Finset (ZMod M)).filter fun c => #(dom A c) = 4;
      let c5 := (Finset.univ : Finset (ZMod M)).filter fun c => #(dom A c) = 5;
      let c6 := (Finset.univ : Finset (ZMod M)).filter fun c => #(dom A c) = 6;
      tS A ≤ #(oP A 1 2) ∧ #(oP A 1 4) ≤ #(oP A (-1) 4) ∧
      #(oP A 1 3) ≤ #(oP A (-1) 3) ∧ #(oP A 1 2) - tS A ≤ #(oP A (-1) 2) ∧
      2 * tS A ≤ 3 * (#(oP A (-1) 4) - #(oP A 1 4)) ∧
      (∀ j : ℕ, 2 ≤ j → j ≤ 4 → ∑ p ∈ oP A (-1) (j : ℤ), ∑ r ∈ (hX A p.1 p.2).filter (fun r => eT p.1 p.2 r = 0), (1 : ℚ) / (4 : ℚ) ^ #r.1 ≤ (1 / (2 : ℚ) ^ (j + 2)) * ((#(oP A (-1) (j : ℤ)) : ℚ) - (#(oP A 1 (j : ℤ)) : ℚ) + (if j = 2 then (tS A : ℚ) else 0))) ∧
      5 * #c5 = #(oP A (-1) 4) - #(oP A 1 4) + 2 * #(oP A 1 3) + tS A ∧
      6 * #c6 = #(oP A (-1) 5) + 2 * #(oP A 1 4) ∧
      #(oP A (-1) 3) - #(oP A 1 3) + 2 * (#(oP A 1 2) - tS A) ≤ 4 * #c4 ∧
      3 * (#(oP A (-1) 3) + #(oP A 1 3) + #(oP A (-1) 4) + #(oP A 1 4) + #(oP A (-1) 5)) + (#(oP A (-1) 2) + #(oP A 1 2)) ≤ 3 * #A ∧
      5 * #c5 + 6 * #c6 ≤ #A ∧
      (#A ≤ 7 → 3 * (#(oP A (-1) 4) - #(oP A 1 4)) + #(oP A 1 3) = 2 * tS A) ∧
      (#A ≤ 9 → #c6 = 0) ∧ (#A ≤ 14 → #c6 ≤ 1) ∧
      (#A ≤ 12 → (#A / 5) * #c6 + #c5 ≤ #A / 5) ∧
      (10 ≤ #A → #A ≤ 12 → (12 - #A) * #c6 ≤ #(oP A 1 4)) ∧
      (#A = 10 → 8 * #c6 + 4 * #c4 ≤ 8) ∧ (#A = 10 → #(oP A (-1) 2) + 27 * #c6 ≤ 30) :=
    ⟨hTB2, by omega, by omega, hB2V2, by omega, fun j hj2 hj4 => by
        have hj := hE9 j (by omega) (by omega)
        by_cases h2' : j = 2
        · subst h2'; simpa using hj
        · simpa [h2', show (j : ℤ) ≠ 2 by omega, show (2 : ℚ) ^ ((j : ℤ) + 2) = (2 : ℚ) ^ (j + 2) by exact_mod_cast zpow_natCast (2 : ℚ) (j + 2)] using hj,
      by omega, by omega, by omega, by rw [hn]; omega, by rw [hn]; omega,
      fun _ => by omega, fun _ => hK6, fun _ => by omega, fun _ => by rw [hn]; omega, fun _ _ => by omega, fun _ => by omega, fun _ => by omega⟩
  have hS95 : let c6 := (Finset.univ : Finset (ZMod M)).filter fun c => #(dom A c) = 6;
      let B4 := #(oP A 1 4);
      let L (s a b : ℕ) := #((Finset.univ : Finset (ZMod M)).filter fun z => a ≤ #(pL A s z) ∧ b ≤ #(tL A s z));
      (#A = 10 → 4 * #c6 ≤ L 5 4 0 ∧ 10 * #c6 ≤ L 5 3 1 ∧ 8 * #c6 ≤ L 6 4 0) ∧
      (#A = 12 → 36 * #c6 ≤ L 6 4 0 + 10 * B4) := ⟨fun h' => absurd (hn.symm.trans h') (by omega), fun h' => absurd (hn.symm.trans h') (by omega)⟩
  have hFeas := mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE hS95
  have hV2n : (mN #A : ℚ) = 128 := by rw [hn]; norm_num [mN]
  have hVd : (medD #A : ℚ) = 21 := by rw [hn]; norm_num [medD]
  have hZ_eq : Z = lK A 4 := Finset.ext fun z => by simp only [Z, lK, IsWordOf, wordSum, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  have hx_eq : ∀ z, x z = #(pL A 4 z) := fun z => congrArg Finset.card (by rw [hP_eq]; norm_num only [Nat.reduceSub])
  have hy_eq : ∀ z, y z = #(tL A 4 z) := fun z => congrArg Finset.card (by rw [hY_eq]; norm_num only [Nat.reduceSub])
  rcases hC7 with hk0 | ⟨hC30, hC03⟩
  · have hk0' : #((Finset.univ : Finset (ZMod M)).filter fun c => #(dom A c) = 5) = 0 := by rw [hK_eq 5]; exact hk0
    exact n7_T0_unsat (mV A 2 5) hn rfl rfl hFeas (by dsimp [mV]; rw [hT3k, hk0']; simp)
  · have hk1 : #((Finset.univ : Finset (ZMod M)).filter fun c => #(dom A c) = 5) = 1 := by
      by_contra hne
      have hk0' : #((Finset.univ : Finset (ZMod M)).filter fun c => #(dom A c) = 5) = 0 := by omega
      exact n7_T0_unsat (mV A 2 5) hn rfl rfl hFeas (by dsimp [mV]; rw [hT3k, hk0']; simp)
    have hC30' : 3 ≤ #((lK A 4).filter fun z => 3 ≤ #(pL A 4 z) ∧ #(pL A 4 z) ≤ 4 ∧ #(pL A 4 z) + #(tL A 4 z) ≤ 7) :=
      hC30.trans (Finset.card_le_card fun z hz => by
        have ⟨hm, h1', h2', h3'⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hZ_eq ▸ hm, hx_eq z ▸ h1', hx_eq z ▸ h2', by rw [← hx_eq z, ← hy_eq z]; exact h3'⟩)
    have hC03' : 1 ≤ #((lK A 4).filter fun z => 3 ≤ #(tL A 4 z) ∧ 0 < #(pL A 4 z) + #(tL A 4 z) ∧ #(pL A 4 z) + #(tL A 4 z) ≤ 7 ∧ (#(pL A 4 z) < 2 ∨ #(pL A 4 z) ≤ 4)) :=
      hC03.trans (Finset.card_le_card fun z hz => by
        have ⟨hm, h1', h2'⟩ := Finset.mem_filter.mp hz
        refine Finset.mem_filter.mpr ⟨hZ_eq ▸ hm, hy_eq z ▸ h1', ?_, ?_, ?_⟩
        · rw [← hx_eq z, ← hy_eq z]; have : 3 ≤ y z := h1'; omega
        · rw [← hx_eq z, ← hy_eq z]; exact h2'
        · right; rw [← hx_eq z]; have : 3 ≤ y z := h1'; have : x z + y z ≤ 7 := h2'; omega)
    have hfold_eq : ∀ (L : List (ℕ × ℕ)) (acc : ℚ),
        L.foldl (fun a p => a + (zCount A 4 p.1 p.2 : ℚ) / 128) acc =
        acc + (L.map fun p => (zCount A 4 p.1 p.2 : ℚ)).sum / 128 := by
      intro L; induction L with
      | nil => intro acc; simp
      | cons p tl ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
    have hnd_sum : ∀ (L : List (ℕ × ℕ)) (g : ℕ × ℕ → ℚ), L.Nodup →
        ∑ p ∈ L.toFinset, g p = (L.map g).sum := by
      intro L g hnd; induction L with
      | nil => simp
      | cons a t ih =>
        rcases List.nodup_cons.mp hnd with ⟨ha, ht⟩
        rw [List.toFinset_cons, Finset.sum_insert (by simpa using ha), List.map_cons, List.sum_cons, ih ht]
    have hsum_ge : ∀ (L : List (ℕ × ℕ)) (S : Finset (ZMod M)), L.Nodup → S ⊆ lK A 4 →
        (∀ z ∈ S, (#(pL A 4 z), #(tL A 4 z)) ∈ L) →
        (#S : ℚ) / 128 ≤ L.foldl (fun a p => a + (zCount A 4 p.1 p.2 : ℚ) / 128) 0 := by
      intro L S hnd hsub hmem
      rw [hfold_eq, zero_add]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have hcard : #S ≤ ∑ p ∈ L.toFinset, zCount A 4 p.1 p.2 := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun z => (#(pL A 4 z), #(tL A 4 z))) (t := L.toFinset) (fun z hz => List.mem_toFinset.mpr (hmem z hz))]
        refine Finset.sum_le_sum fun p _ => Finset.card_le_card fun z hz => ?_
        have ⟨hzS, hp⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hsub hzS, congrArg Prod.fst hp, congrArg Prod.snd hp⟩
      calc (#S : ℚ) ≤ ∑ p ∈ L.toFinset, (zCount A 4 p.1 p.2 : ℚ) := by exact_mod_cast hcard
        _ = (L.map fun p => (zCount A 4 p.1 p.2 : ℚ)).sum := hnd_sum L _ hnd
    have hmem1 : ∀ a : Fin 5, ∀ b : Fin 8, 3 ≤ a.1 → a.1 + b.1 ≤ 7 → (a.1, b.1) ∈ (zL 7 4).filter (fun p => decide (3 ≤ p.1)) := by decide
    have hmem2 : ∀ a : Fin 5, ∀ b : Fin 8, 3 ≤ b.1 → a.1 + b.1 ≤ 7 → (a.1, b.1) ∈ (zL 7 4).filter (fun p => decide (3 ≤ p.2)) := by decide
    have hQ30 : (3 : ℚ) / 128 ≤ ((zL 7 4).filter (fun p => decide (3 ≤ p.1))).foldl (fun a p => a + (zCount A 4 p.1 p.2 : ℚ) / 128) 0 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hC30') (by norm_num)).trans (hsum_ge _ _ (by decide) (Finset.filter_subset _ _) fun z hz => by
        rcases (Finset.mem_filter.mp hz).2 with ⟨h1', h2', h3'⟩
        exact hmem1 ⟨#(pL A 4 z), by omega⟩ ⟨#(tL A 4 z), by omega⟩ h1' h3')
    have hQ03 : (1 : ℚ) / 128 ≤ ((zL 7 4).filter (fun p => decide (3 ≤ p.2))).foldl (fun a p => a + (zCount A 4 p.1 p.2 : ℚ) / 128) 0 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hC03') (by norm_num)).trans (hsum_ge _ _ (by decide) (Finset.filter_subset _ _) fun z hz => by
        rcases (Finset.mem_filter.mp hz).2 with ⟨h1', _, h3', _⟩
        exact hmem2 ⟨#(pL A 4 z), by omega⟩ ⟨#(tL A 4 z), by omega⟩ h1' h3')
    exact n7_T3_unsat (mV A 2 5) hn rfl rfl hFeas (by dsimp [mV]; rw [hT3k, hk1, hVd]; norm_num) (by dsimp [mV]; simpa only [hV2n] using hQ30) (by dsimp [mV]; simpa only [hV2n] using hQ03)
