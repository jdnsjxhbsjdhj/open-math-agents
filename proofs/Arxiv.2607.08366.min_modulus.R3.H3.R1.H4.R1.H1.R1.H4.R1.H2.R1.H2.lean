import OMAReductions.R_Arxiv_2607_08366_min_modulus_R3_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
open Finset
open scoped Classical
open Arxiv.«2607.08366»
structure cD where
  n:Nat
  hFix:Nat
  uWin:Nat
  scale:Nat
  rows:List (Nat×Int×Int×Int)
private def decCert (n hFix uWin scale cnt blob:Nat):cD:=
  let readU (b:Nat):Nat×Nat:=
    let rec go (b acc sh fuel:Nat):Nat×Nat:=
      match fuel with
      | 0=>(acc,b)
      | f+1=>
        let byte:=b &&& 0x7f
        let acc':=acc ||| (byte <<< sh)
        if b &&& 0x80== 0 then (acc',b >>> 8)
        else go (b >>> 8) acc' (sh+7) f
    go b 0 0 16
  let decZ (z:Nat):Int:=if z &&& 1== 0 then Int.ofNat (z >>> 1) else -Int.ofNat ((z >>> 1)+1)
  let rec goRows (b:Nat) (k:Nat) (acc:List (Nat×Int×Int×Int)):List (Nat×Int×Int×Int):=
    match k with
    | 0=>acc.reverse
    | k' +1=>
      let (tid,b1):=readU b
      let (a1,b2):=readU b1
      let (a2,b3):=readU b2
      let (y,b4):=readU b3
      goRows b4 k' ((tid,decZ a1,decZ a2,decZ y) :: acc)
  ⟨n,hFix,uWin,scale,goRows blob cnt []⟩
private abbrev qme:=@mem_of_mem_erase
private abbrev qba:=@Bool.and_eq_true
private abbrev qmc:=@List.map_cons
private abbrev qsc:=@List.sum_cons
private abbrev qmn:=@List.map_nil
private abbrev qsn:=@List.sum_nil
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
private abbrev qcp:=@Finset.card_pos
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
private abbrev lfc:=@List.foldl_cons
private abbrev nco:=@Nat.cast_ofNat
private abbrev ccs:=@Classical.choose_spec
private abbrev nne2:=@Finset.not_nonempty_iff_eq_empty
private abbrev ms2:=@Finset.mem_singleton_self
private abbrev as2:=@Finset.add_sum_erase
private abbrev is2:=@Finset.insert_subset
private abbrev mi2:=@Finset.mem_image_of_mem
private abbrev sbl:=@Finset.sum_boole
private abbrev nca:=@Nat.cast_add
private abbrev bat:=@Bool.and_true
private abbrev az0:=@add_zero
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
 · have:x∉A\S:=fun h=>(msd.mp h).2 e;simp only[this,itf,az0] at d;simpa[e] using d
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
variable [hss_m:Fact (∀{N}(hN:0< N){A E:Finset (ZMod N)},E⊆A→ IsValidMod A→ Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠ s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→ let w (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/2^(#r.1+#r.2);((∀ r∈F,r.1.Nonempty∨r.2.Nonempty)→ ∑ r∈F,(1:ℚ)/Nat.choose (#r.1+#r.2) #r.1≤1)∧∀ d,(∀ r∈F,∑ x∈r.1,x- ∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→ ∑ r∈F,w r<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→#(F.filter fun r=>#r.1=2)≤3∧ ∑ r∈F,w r≤67/256∧ ∑ r∈F,w r+(3/512:ℚ)*#(F.filter fun r=>#r.1=2)≤137/512)∧((∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧ ∑ r∈F,w r≤9/32))]
lemma ze {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z3 F) :
 ∑ r∈F,z5 r≤1:=by
 by_cases a:∀ r∈F,r.1.Nonempty∨r.2.Nonempty
 · exact (hss_m.out hN hEA hA hinj hsub hcross).1 a
 · push_neg at a;rcases a with ⟨r0,hr0,h1,h2⟩
   have hF:F={r0}:=ext fun s=>⟨fun hs=>by
    rw[ms];by_contra hne';have hx:=(hcross r0 hr0 s hs (Ne.symm hne')).1;rw[h1,Finset.empty_inter] at hx;exact not_nonempty_empty hx,
    fun hs=>ms.mp hs ▸ hr0⟩
   rw[hF,ssn];unfold z5;simp[h1,h2]
lemma zf {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z3 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hbal:∀ r∈F,#r.1=#r.2∧1≤#r.1): ∑ r∈F,z4 r<1 / 3:=
 ((hss_m.out hN hEA hA hinj hsub hcross).2 δ hdisp).1 hbal
lemma wn {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z3 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hbal:∀ r∈F,#r.1=#r.2∧2≤#r.1) :
 #(F.filter fun r=>#r.1=2)≤3∧ ∑ r∈F,z4 r≤67 / 256∧
 ∑ r∈F,z4 r+(3 / 512:ℚ)*#(F.filter fun r=>#r.1=2)≤67 / 256+3 / 512:=by
 have h:=((hss_m.out hN hEA hA hinj hsub hcross).2 δ hdisp).2.1 hbal
 exact ⟨h.1,h.2.1,by simpa only[z4,show (137 / 512:ℚ)=67 / 256+3 / 512 by norm_num] using h.2.2⟩
lemma bal_m1_m {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z3 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hbal:∀ r∈F,#r.1=#r.2∧2≤#r.1): ∑ r∈F,z4 r≤67 / 256:=
 (wn hN hEA hA hinj hsub hcross hdisp hbal).2.1
lemma wI {N:ℕ} (hN:0< N) {A E:Finset (ZMod N)} (hEA:E⊆A) (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod N=>2*x) A) {F:Finset (SRow (ZMod N))}
 (hsub:∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2) (hcross:z3 F)
 {δ:ZMod N} (hdisp:∀ r∈F,∑ x∈r.1,x - ∑ x∈r.2,x=δ)
 (hg1:∀ r∈F,#r.1=#r.2+1∧1≤#r.2) :
 #(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧ ∑ r∈F,z4 r≤9 / 32:=
 ((hss_m.out hN hEA hA hinj hsub hcross).2 δ hdisp).2.2 hg1
lemma wA {M:ℕ} {A S:Finset (ZMod M)} (hSA:S⊆A) :
 ∑ z∈A,(if z∈S then 1 else 0:ℕ)=#S:=by
 rw[sbl,Nat.cast_id];congr 1;ext z;simp only[mf];exact ⟨fun h=>h.2,fun h=>⟨hSA h,h⟩⟩
lemma wB {M:ℕ} {A S:Finset (ZMod M)} (hSA:S⊆A) :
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
lemma vF {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 {r:SRow (ZMod M)} (hr:r∈fE A b a):b∉r.2∧a∉r.1:=by
 have ⟨hpr,hdis,_,hlen,hsum⟩:=mf.mp hr;have c:=mpw.mp (mem_product.mp hpr).1;have d:=mpw.mp (mem_product.mp hpr).2;have e:∀ b a:ZMod M,b∈A→ a∈A→ b≠ a→∀ P Q:Finset (ZMod M),
  P⊆A→ Q⊆A→ Disjoint P Q→#P=#Q→2*b+ ∑ x∈P,x=2*a+ ∑ x∈Q,x→ b∉Q:=by
  intro b a hbA haA hba P Q hPA hQA hdis hlen hsum hbQ;have f:b∉P:=fun h=>dl.mp hdis h hbQ;have g:insert b P⊆A:=is2 hbA hPA
  let m:ZMod M→ℕ:=fun z=>(if z∈Q.erase b then 1 else 0)+(if z=a then 2 else 0)
  have j: ∑ z∈A,m z=#(insert b P):=by
   rw[sad,wA ((es _ _).trans hQA),
    show ∑ z∈A,(if z=a then 2 else 0)=2 by simp[haA],
    cem hbQ,cin f]
   have:=qcp.mpr ⟨b,hbQ⟩;omega
  have k: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈insert b P,z:=by
   have l: ∑ z∈A,(m z:ZMod M)*z=
    (∑ z∈A,((if z∈Q.erase b then 1 else 0:ℕ):ZMod M)*z)+
    ∑ z∈A,if z=a then (2:ZMod M)*z else 0:=by
    rw[← sad];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
   have n:=as2 Q id hbQ;dsimp[id] at n;rw[l,wB ((es _ _).trans hQA),
    show ∑ z∈A,(if z=a then (2:ZMod M)*z else 0)=2*a by simp[haA],
    sum_insert f]
   linear_combination n - hsum
  have o:=z1 hA g m j k a haA;dsimp[m] at o;simp only[itt] at o;split_ifs at o <;> omega
 exact ⟨e b a hbA haA hba r.1 r.2 c d hdis hlen hsum,
  e a b haA hbA hba.symm r.2 r.1 d c hdis.symm hlen.symm hsum.symm⟩
lemma vc {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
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
  intro r hr;have ⟨hpr,hdis,hne,hlen,hsum⟩:=mf.mp hr;have d:=mpw.mp (mem_product.mp hpr).1;have e:=mpw.mp (mem_product.mp hpr).2;have ⟨hb_nQ,ha_nP⟩:=vF hA hbA haA hba hr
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
  exact ⟨d,e,hdis,by linear_combination hsum,hlen,qcp.mpr hne,f,g⟩
 have l:z3 (fE A b a):=fun r1 h1 r2 h2 hne=>by
  have m:∀ x y:SRow (ZMod M),x∈fE A b a→ y∈fE A b a→ x≠ y→(x.1∩y.2).Nonempty:=by
   intro x y hx hy hi;by_contra he;rw[nne2] at he;have hd:Disjoint x.1 y.2:=disjoint_iff_inter_eq_empty.mpr he;have bx:=c x hx;have by_:=c y hy;have n:=z1 hA (union_subset bx.1 by_.2.1)
    (fun z=>(if z∈x.2 then 1 else 0)+(if z∈y.1 then 1 else 0))
    (by rw[sad,wA bx.2.1,wA by_.1,cud hd]
        have o:=bx.2.2.2.2.1;have p:=by_.2.2.2.2.1;omega)
    (by have: ∑ z∈A,(((if z∈x.2 then 1 else 0)+(if z∈y.1 then 1 else 0):ℕ):ZMod M)*z=
         (∑ z∈A,((if z∈x.2 then 1 else 0:ℕ):ZMod M)*z)+(∑ z∈A,((if z∈y.1 then 1 else 0:ℕ):ZMod M)*z):=by
         rw[← sad];exact sum_congr rfl fun z _ => by push_cast;ring
        rw[this,wB bx.2.1,wB by_.1,sum_union hd]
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
lemma vL {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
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
     rw[sad,wA hPA,show ∑ z∈A,(if z=c then 2 else 0)=2 by simp[hcA],
      cin (by simp[hua.symm,l]),cin hnu];omega
    have h: ∑ z∈A,(m z:ZMod M)*z= ∑ z∈insert a (insert u Q),z:=by
     have j: ∑ z∈A,(m z:ZMod M)*z=
      (∑ z∈A,((if z∈P then 1 else 0:ℕ):ZMod M)*z)+ ∑ z∈A,if z=c then (2:ZMod M)*z else 0:=by
      rw[← sad];exact sum_congr rfl fun z _ => by dsimp[m];push_cast;split_ifs <;> ring
     rw[j,wB hPA,show ∑ z∈A,(if z=c then (2:ZMod M)*z else 0)=2*c by simp[hcA],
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
lemma wt {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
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
 refine ⟨by rw[l,card_singleton],by rw[n,card_singleton],l.trans n.symm,fun r hr=>?_⟩;have ⟨hE1a,hE1b⟩:=vL hA hbA haA hba hr;rcases hE1a with ha | hsub2;· exact oL ha
 rcases hE1b with hb | hsub1;· exact oR hb
 exact absurd (hsub2 hu0) (dl.mp (mf.mp hr).2.1 (hsub1 hv0))
lemma w0 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a) :
 mT A a b=mT A b a:=by
 have c:∀ r:SRow (ZMod M),r∈mE A b a↔r.swap∈mE A a b:=fun r=>by
  constructor
  · intro hr;have ⟨hfe,hc⟩:=mf.mp hr;have ⟨hpr,hdis,hne,hlen,hsum⟩:=mf.mp hfe;have ⟨h1,h2⟩:=mem_product.mp hpr
    have d:r.2.Nonempty:=qcp.mp (by rw[← hlen];exact qcp.mpr hne)
    exact mf.mpr ⟨mf.mpr ⟨mem_product.mpr ⟨h2,h1⟩,hdis.symm,d,hlen.symm,hsum.symm⟩,by dsimp[Prod.swap];rw[← hlen];exact hc⟩
  · intro hr;have ⟨hfe,hc⟩:=mf.mp hr;have ⟨hpr,hdis,hne,hlen,hsum⟩:=mf.mp hfe;have ⟨h2,h1⟩:=mem_product.mp hpr;dsimp[Prod.swap] at hlen hc hne
    have d:r.1.Nonempty:=qcp.mp (by rw[← hlen];exact qcp.mpr hne)
    exact mf.mpr ⟨mf.mpr ⟨mem_product.mpr ⟨h1,h2⟩,hdis.symm,d,hlen.symm,hsum.symm⟩,by rw[← hlen];exact hc⟩
 unfold mT;by_cases h1:(mE A b a).Nonempty
 · have h2:(mE A a b).Nonempty:=⟨(Classical.choose h1).swap,(c _).mp (ccs h1)⟩
   rw[dif_pos h2,dif_pos h1];have e:=(vc hA hinj haA hbA hba.symm).2.2;have f:Classical.choose h2=(Classical.choose h1).swap:=
    card_le_one.mp e _ (ccs h2) _ ((c _).mp (ccs h1))
   rw[f];congr 1;unfold eT;dsimp[Prod.swap];omega
 · have h2:¬ (mE A a b).Nonempty:=fun ⟨r,hr⟩=>h1 ⟨r.swap,(c r.swap).mpr (by simpa using hr)⟩
   rw[dif_neg h2,dif_neg h1]
lemma wa {M:ℕ} {A:Finset (ZMod M)} (b a:ZMod M):pJ A a b=pJ A b a:=by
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
   have f:r0∈mE A b a:=ccs hm;have g:r0∈fE A b a:=(mf.mp f).1;have k:#r0.1=1:=(mf.mp f).2;have l:=(vc hA hinj hbA haA hba).1 r0 g;have m:#r0.2=1:=l.2.2.2.2.1.symm.trans k;rcases ce1.mp k with ⟨u,hu⟩;rcases ce1.mp m with ⟨v,hv⟩
   have n:u≠ v:=fun h=>by
    have h1:u∈r0.1:=by rw[hu];simp
    have h2:u∈r0.2:=by rw[hv,h];simp
    exact dl.mp l.2.2.1 h1 h2
   have o:u∈A:=l.1 (by rw[hu];simp)
   have p:v∈A:=l.2.1 (by rw[hv];simp)
   have ⟨hb_nQ,ha_nP⟩:=vF hA hbA haA hba g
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
    rw[r,if_pos hub,if_neg hva];have z:=vL hA hbA haA hba g;have ha:v≠ b:=fun h=>n (hub.trans h.symm)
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
     have ⟨_,_,hheq,_⟩:=wt hA hbA haA hba hn1 hn2;rcases hn1 with ⟨w,hw⟩;have hn:w=v:=ms.mp (hg hw)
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
    rw[r,if_neg hub,if_pos hva];have z:=vL hA hbA haA hba g;have hz:u≠ a:=fun h=>n (h.trans hva.symm)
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
     have ⟨_,_,hheq,_⟩:=wt hA hbA haA hba hn1 hn2;rcases hn2 with ⟨w,hw⟩;have hwu:w=u:=ms.mp (hac hw)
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
    rw[r,if_neg hub,if_neg hva];have z:=vL hA hbA haA hba g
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
     have ⟨_,_,hheq,_⟩:=wt hA hbA haA hba hn1 hn2;rcases hn1 with ⟨w,hw⟩;exact n ((ms.mp (hac (hheq ▸ hw))).symm.trans (ms.mp (hg hw)))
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
def z1a {M:ℕ} (A:Finset (ZMod M)) (c b:ZMod M):Prop:=
 b∈dom A c∧sM c b∈dom A c∧sM c (sM c b)∈dom A c∧
  sM c (sM c (sM c b))=b
noncomputable def oP {M:ℕ} (A:Finset (ZMod M)) (m j:ℤ):Finset (ZMod M×ZMod M):=
 A.offDiag.filter fun p=>mT A p.1 p.2=m∧pJ A p.1 p.2=j∧(oA A p.1 p.2).Nonempty
noncomputable def tS {M:ℕ} [NeZero M] (A:Finset (ZMod M)):ℕ:=
 ((univ:Finset (ZMod M)).filter fun c=>#(dom A c)=5).sum fun c=>
  #((dom A c).filter fun b=>z1a A c b)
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
lemma z1b {M:ℕ} [NeZero M] :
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
lemma z1c {M:ℕ} [NeZero M] :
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
lemma wD {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (d:ZMod M) :
 #(A.offDiag.filter fun p=>p.1 - p.2=d)≤1:=by
 refine card_le_one.mpr fun p1 h1 p2 h2=>?_;have ⟨hp1,hd1⟩:=mf.mp h1;have ⟨hp2,hd2⟩:=mf.mp h2;have ⟨hb1,ha1,hne1⟩:=mo.mp hp1;have ⟨hb2,ha2,_⟩:=mo.mp hp2
 rcases z2 hA hinj hb1 ha2 hb2 ha1 (by linear_combination hd1 - hd2) with ⟨hb,ha⟩ | ⟨he,_⟩
 · exact Prod.ext hb ha.symm
 · exact absurd he hne1
lemma z1e {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) :
 #(A.offDiag.filter fun p=>mT A p.1 p.2=2)≤2:=by
 rcases z1b (M:=M) with ⟨k,hk⟩;have c:(A.offDiag.filter fun p=>mT A p.1 p.2=2)⊆
  (A.offDiag.filter fun p=>p.1 - p.2=k)∪(A.offDiag.filter fun p=>p.1 - p.2=-k):=by
  intro ⟨b,a⟩ hp;have ⟨hmem,hm2⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hmem;unfold mT at hm2;by_cases h:(mE A b a).Nonempty
  · rw[dif_pos h] at hm2
    have d:eT b a (Classical.choose h)=2:=by
     have:((eT b a (Classical.choose h):ℕ):ℤ)=2:=hm2;exact_mod_cast this
    have e:=ccs h;have ⟨hfe,hc1⟩:=mf.mp e;have ⟨_,_,_,_,hsum⟩:=mf.mp hfe
    have f:b∈(Classical.choose h).1∧a∈(Classical.choose h).2:=by
     unfold eT at d;split_ifs at d <;> first | omega | exact ⟨‹_›,‹_›⟩
    have g:#(Classical.choose h).2=1:=
     (vc hA hinj hbA haA hba).1 _ hfe |>.2.2.2.2.1.symm.trans hc1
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
   _≤1+1:=Nat.add_le_add (wD hA hinj k) (wD hA hinj (-k))
lemma z1f {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) :
 ∑ p∈A.offDiag,(pJ A p.1 p.2).natAbs=
  2*#(A.offDiag.filter fun p=>mT A p.1 p.2=0):=by
 have d:∀ p∈A.offDiag,(pJ A p.1 p.2).natAbs=#(oA A p.1 p.2)+#(oA A p.2 p.1):=by
  intro ⟨b,a⟩ hp;have ⟨hbA,haA,hba⟩:=mo.mp hp;unfold pJ;by_cases hb:(oA A b a).Nonempty∧(oA A a b).Nonempty
  · rw[if_pos hb];have ⟨h1,h2,_,_⟩:=wt hA hbA haA hba hb.1 hb.2;rw[h1,h2];rfl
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
      have ⟨hfe,hc1⟩:=mf.mp (ccs t);have j:=(vc hA hinj hbA haA hba).1 _ hfe;have k:#(Classical.choose t).2=1:=j.2.2.2.2.1.symm.trans hc1;have ⟨hb_nQ,ha_nP⟩:=vF hA hbA haA hba hfe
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
    have t:(mE A b a).Nonempty:=⟨_,hr⟩;rw[dif_pos t];have w:=card_le_one.mp (vc hA hinj hbA haA hba).2.2 _ (ccs t) _ hr;rw[w];unfold eT;simp[Ne.symm n,Ne.symm r]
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
lemma z20 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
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
    · rw[if_pos hx,cem hx];have:=qcp.mpr ⟨x,hx⟩;omega
    · rw[if_neg hx,erase_eq_of_notMem hx,az0]
   have l:∀ (S:Finset (ZMod M)) (x:ZMod M),∑ z∈S,z= ∑ z∈S.erase x,z+if x∈S then x else 0:=fun S x=>by
    by_cases hx:x∈S
    · rw[if_pos hx,add_comm];exact (as2 S id hx).symm
    · rw[if_neg hx,erase_eq_of_notMem hx,az0]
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
   rcases mi.mp hg with ⟨r,hr,rfl⟩;have w:=hF hr;have ⟨hpr,hdis,_,_,_⟩:=mf.mp w;have y:=mpw.mp (mem_product.mp hpr).1;have h2A:=mpw.mp (mem_product.mp hpr).2;have ⟨hb_nQ,ha_nP⟩:=vF hA hbA haA hba w;exact ⟨fun x hx=>me.mpr ⟨fun h=>ha_nP (h ▸ qme hx),me.mpr ⟨(me.mp hx).1,y (qme hx)⟩⟩,
    fun x hx=>me.mpr ⟨(me.mp hx).1,me.mpr ⟨fun h=>hb_nQ (h ▸ qme hx),h2A (qme hx)⟩⟩,
    hdis.mono (es _ _) (es _ _)⟩
 · intro g1 hg1 g2 hg2 hne
   rcases mi.mp hg1 with ⟨r1,h1,rfl⟩;rcases mi.mp hg2 with ⟨r2,h2,rfl⟩;have h12:r1≠ r2:=fun h=>hne (congrArg f h);have ⟨hc1,hc2⟩:=hcr r1 h1 r2 h2 h12;have ⟨hb_nQ1,ha_nP1⟩:=vF hA hbA haA hba (hF h1);have ⟨hb_nQ2,ha_nP2⟩:=vF hA hbA haA hba (hF h2);refine ⟨?_,?_⟩
   · rcases hc1 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;exact ⟨x,mem_inter.mpr ⟨me.mpr ⟨fun h=>hb_nQ2 (h ▸ hx2),hx1⟩,me.mpr ⟨fun h=>ha_nP1 (h ▸ hx1),hx2⟩⟩⟩
   · rcases hc2 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;exact ⟨x,mem_inter.mpr ⟨me.mpr ⟨fun h=>hb_nQ1 (h ▸ hx2),hx1⟩,me.mpr ⟨fun h=>ha_nP2 (h ▸ hx1),hx2⟩⟩⟩
lemma ww {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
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
 have e:r0∈mE A b a:=ccs c;have ⟨hr0,hc1⟩:=mf.mp e;have j:=(vc hA hinj hbA haA hba).1 r0 hr0;have k:#r0.2=1:=j.2.2.2.2.1.symm.trans hc1;rcases ce1.mp hc1 with ⟨v,hv⟩;rcases ce1.mp k with ⟨u,hu⟩
 have l:v∈A:=j.1 (by rw[hv];simp)
 have m:u∈A:=j.2.1 (by rw[hu];simp)
 have ⟨hb_nQ,ha_nP⟩:=vF hA hbA haA hba hr0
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
 have ha:=(vc hA hinj hbA haA hba).2.1
 have hHu:oA A b a⊆{u}:=fun w hw=>by
  rcases (vL hA hbA haA hba hr0).1 with ha_in | hsub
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
   have mr:=hc r hr;have br:=(vc hA hinj hbA haA hba).1 r (mf.mp hr).1;exact ⟨fun x hx=>me.mpr ⟨fun h=>mr.2.2.2 (h ▸ qme hx),me.mpr ⟨(me.mp hx).1,br.1 (qme hx)⟩⟩,
    fun x hx=>me.mpr ⟨(me.mp hx).1,me.mpr ⟨fun h=>mr.2.2.1 (h ▸ qme hx),br.2.1 (qme hx)⟩⟩,
    br.2.2.1.mono (es _ _) (es _ _)⟩
 · intro g1 hg1 g2 hg2 c
   rcases mi.mp hg1 with ⟨r1,h1,rfl⟩;rcases mi.mp hg2 with ⟨r2,h2,rfl⟩
   have h12:r1≠ r2:=fun h=>c (by rw[h])
   have ⟨c1,c2⟩:=ha r1 (mf.mp h1).1 r2 (mf.mp h2).1 h12;have m1:=hc r1 h1;have m2:=hc r2 h2;refine ⟨?_,?_⟩
   · rcases c1 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;exact ⟨x,mem_inter.mpr ⟨me.mpr ⟨fun h=>m2.2.2.1 (h ▸ hx2),hx1⟩,me.mpr ⟨fun h=>m1.2.2.2 (h ▸ hx1),hx2⟩⟩⟩
   · rcases c2 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;exact ⟨x,mem_inter.mpr ⟨me.mpr ⟨fun h=>m1.2.2.1 (h ▸ hx2),hx1⟩,me.mpr ⟨fun h=>m2.2.2.2 (h ▸ hx1),hx2⟩⟩⟩
 · intro g hg;rcases mi.mp hg with ⟨r,hr,rfl⟩;have mr:=hc r hr;have br:=(vc hA hinj hbA haA hba).1 r (mf.mp hr).1;have s1:=as2 r.1 id mr.1;dsimp[id] at s1;have s2:=as2 r.2 id mr.2.1;dsimp[id] at s2;dsimp only;linear_combination br.2.2.2.1+s1 - s2 - z
 · intro g hg;rcases mi.mp hg with ⟨r,hr,rfl⟩;have mr:=hc r hr;have ⟨hrF,hge2⟩:=mf.mp hr;have br:=(vc hA hinj hbA haA hba).1 r hrF;dsimp only;rw[cem mr.1,cem mr.2.1];omega
 · intro r hr;have mr:=hc r hr;have ⟨hrF,hge2⟩:=mf.mp hr;have br:=(vc hA hinj hbA haA hba).1 r hrF;have c1:=cem mr.1;have c2:=cem mr.2.1;refine ⟨c1,c2,?_⟩;unfold z4;dsimp only
   have hp:(4:ℚ)^#r.1=(2:ℚ)^(2*#r.1):=by rw[show (4:ℚ)=2^2 by norm_num,← pow_mul]
   rw[c1,c2,hp,show #r.1 - 1+(#r.2 - 1)=2*#r.1 - 2 by omega]
   have hj:(2:ℚ)^(2*#r.1)=4*(2:ℚ)^(2*#r.1 - 2):=by
    have:2*#r.1=2+(2*#r.1 - 2):=by omega
    rw[this,pow_add];norm_num
   rw[hj];field_simp
lemma wW {M:ℕ} (hM:0< M) {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 (hm:mT A b a=-1∨mT A b a=0) :
 let η:ℕ:=if mT A b a=0 then 1 else 0
 ∑ r∈hX A b a,
  (1:ℚ) / (Nat.choose (2*#r.1 - eT b a r - 2*η)
   (#r.1 - η - (if eT b a r=2 then 1 else 0)):ℚ)≤1:=by
 intro η;have c:hX A b a⊆fE A b a:=fsu _ _;have d:z3 (hX A b a):=fun r1 h1 r2 h2 hne=>
  (vc hA hinj hbA haA hba).2.1 r1 (c h1) r2 (c h2) hne
 have e:=z20 hA hbA haA hba c d;rcases hm with hm1 | hm0
 · have hη0:η=0:=by dsimp[η];simp[hm1]
   rw[hη0];have f:=ze hM ((es _ _).trans (es _ _)) hA hinj e.2.1 e.2.2;rw[sum_image e.1] at f;refine le_trans (le_of_eq (sum_congr rfl fun r hr=>?_)) f;have br:=(vc hA hinj hbA haA hba).1 r (c hr);unfold z5;dsimp only
   have c1:#(r.1.erase b)=#r.1 - if b∈r.1 then 1 else 0:=by
    by_cases hb:b∈r.1 <;> simp[hb,cem]
   have c2:#(r.2.erase a)=#r.2 - if a∈r.2 then 1 else 0:=by
    by_cases ha:a∈r.2 <;> simp[ha,cem]
   have j:#(r.1.erase b)+#(r.2.erase a)=2*#r.1 - eT b a r:=by
    have hl:=br.2.2.2.2.1;unfold eT;split_ifs at c1 c2 ⊢ <;> omega
   rw[j,Nat.sub_zero];simp only[Nat.sub_zero];congr 2;unfold eT;have k:=(mf.mp hr).2;have hl:=br.2.2.2.2.1;by_cases hb:b∈r.1 <;> by_cases ha:a∈r.2
   · simp only[hb,ha,itt,Nat.reduceAdd] at c1 ⊢;rw[c1]
   · simp only[hb,ha,itt,itf,az0,Nat.reduceEqDiff] at c1 ⊢
     rw[c1,Nat.sub_zero,show 2*#r.1 - 1=#r.1+(#r.1 - 1) by omega,Nat.choose_symm_add]
   · simp only[hb,ha,itt,itf,za0,Nat.reduceEqDiff] at c1 ⊢;rw[c1]
   · simp only[hb,ha,itf,az0,Nat.reduceEqDiff] at c1 ⊢;rw[c1]
 · have hη1:η=1:=by dsimp[η];simp[hm0]
   rw[hη1];rcases ww hA hinj hbA haA hba hm0 with ⟨u,v,_,_,hub,hua,hvb,hva,_,_,_,hmem,_⟩
   let g:SRow (ZMod M)→ SRow (ZMod M):=fun r=>((r.1.erase b).erase u,(r.2.erase a).erase v)
   have l:Set.InjOn g (hX A b a:Set (SRow (ZMod M))):=by
    intro r1 h1 r2 h2 heq;have m1:=hmem r1 h1;have m2:=hmem r2 h2;have m:u∈r1.1.erase b:=me.mpr ⟨hub,m1.1⟩;have n:u∈r2.1.erase b:=me.mpr ⟨hub,m2.1⟩;have o:v∈r1.2.erase a:=me.mpr ⟨hva,m1.2.1⟩;have p:v∈r2.2.erase a:=me.mpr ⟨hva,m2.2.1⟩
    have q:r1.1.erase b=r2.1.erase b:=by rw[← insert_erase m,← insert_erase n];exact congrArg (insert u) (congrArg Prod.fst heq)
    have s:r1.2.erase a=r2.2.erase a:=by rw[← insert_erase o,← insert_erase p];exact congrArg (insert v) (congrArg Prod.snd heq)
    exact e.1 h1 h2 (Prod.ext q s)
   have t:∀ r' ∈(hX A b a).image g,r'.1⊆A∧r'.2⊆A∧Disjoint r'.1 r'.2:=by
    intro r' hr';rcases mi.mp hr' with ⟨r,hr,rfl⟩;have br:=(vc hA hinj hbA haA hba).1 r (c hr);exact ⟨((es _ _).trans (es _ _)).trans br.1,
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
   have f:=ze hM (Finset.Subset.refl A) hA hinj t w;rw[sum_image l] at f;refine le_trans (le_of_eq (sum_congr rfl fun r hr=>?_)) f;have br:=(vc hA hinj hbA haA hba).1 r (c hr);have mr:=hmem r hr;have m:u∈r.1.erase b:=me.mpr ⟨hub,mr.1⟩;have o:v∈r.2.erase a:=me.mpr ⟨hva,mr.2.1⟩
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
   · simp only[hb,ha,itt,itf,az0,Nat.reduceEqDiff] at c1 ⊢
     rw[c1,Nat.sub_zero,show #r.1 - 1 - 1=#r.1 - 2 by omega,show 2*#r.1 - 1 - 2=(#r.1 - 1)+(#r.1 - 2) by omega];exact Nat.choose_symm_add
   · simp only[hb,ha,itt,itf,za0,Nat.reduceEqDiff] at c1 ⊢;rw[c1]
   · simp only[hb,ha,itf,az0,Nat.reduceEqDiff] at c1 ⊢;rw[c1]
lemma wp {M:ℕ} (hM:0< M) {A:Finset (ZMod M)} (hA:IsValidMod A)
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
 intro Fhi M2 M3 F;rcases ww hA hinj hbA haA hba hm0 with ⟨u,v,huA,hvA,hub,hua,hvb,hva,huv,hsum_m,_,hmem,hf_inj,hG_sub,hG_cr,hG_disp,hG_bal,hG_mass⟩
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
      have hn:=(wn hM c hA hinj hG_sub hG_cr hG_disp hm).1;rw[← n] at hn;omega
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
     intro b' a' hb' ha' hne' hm0' hh1;rcases ww hA hinj hb' ha' hne' hm0' with ⟨u',v',hu'A,hv'A,_,ha'u',_,hv'a',huv',hsm',hHu',hmem',hf'_inj,hG'_sub,hG'_cr,hG'_disp,hG'_bal,hG'_mass⟩
     have hal:∀ r∈hX A b' a',a' ∈r.2:=fun r hr=>by
      rcases qcp.mp (by rw[hh1];omega) with ⟨w,hw⟩;have ham:w=u':=ms.mp (hHu' hw);rcases (vL hA hb' ha' hne' (mf.mp hr).1).1 with hay | hsub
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
      rcases mi.mp hg with ⟨r,hr,rfl⟩;have br:=(vc hA hinj hb' ha' hne').1 r (mf.mp hr).1;exact ⟨(es _ _).trans br.1,((es _ _).trans (es _ _)).trans br.2.1,
       br.2.2.1.mono (es _ _) ((es _ _).trans (es _ _))⟩
     have hat:z3 G':=fun g1 h1 g2 h2 hv=>by
      rcases mi.mp h1 with ⟨r1,hr1,rfl⟩;rcases mi.mp h2 with ⟨r2,hr2,rfl⟩;have h12:r1≠ r2:=fun h=>hv (congrArg f' h);have ⟨c1,c2⟩:=hG'_cr _ (mi2 _ hr1) _ (mi2 _ hr2) (fun h=>h12 (hf'_inj hr1 hr2 h));have hav:=(vF hA hb' ha' hne' (mf.mp hr1).1).2;have haw:=(vF hA hb' ha' hne' (mf.mp hr2).1).2;refine ⟨?_,?_⟩
      · rcases c1 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;exact ⟨x,mem_inter.mpr ⟨hx1,me.mpr ⟨fun h=>hav (h ▸ qme hx1),hx2⟩⟩⟩
      · rcases c2 with ⟨x,hx⟩;have ⟨hx1,hx2⟩:=mem_inter.mp hx;exact ⟨x,mem_inter.mpr ⟨hx1,me.mpr ⟨fun h=>haw (h ▸ qme hx1),hx2⟩⟩⟩
     have hax:∀ g∈G',∑ x∈g.1,x - ∑ x∈g.2,x=2*(v' - u')+a':=fun g hg=>by
      rcases mi.mp hg with ⟨r,hr,rfl⟩;have hs:=hG'_disp _ (mi2 _ hr);have hay:a' ∈r.2.erase v':=me.mpr ⟨Ne.symm hv'a',hal r hr⟩;have sa:=as2 (r.2.erase v') id hay;dsimp[id] at sa;dsimp[f'];linear_combination hs - sa
     have haz:∀ g∈G',#g.1=#g.2+1∧1≤#g.1:=fun g hg=>by
      rcases mi.mp hg with ⟨r,hr,rfl⟩;have m:=hG'_mass r hr;have j:=(mf.mp hr).2;have hay:a' ∈r.2.erase v':=me.mpr ⟨Ne.symm hv'a',hal r hr⟩;dsimp[f'];rw[cem hay,m.1,m.2.1];have:=(vc hA hinj hb' ha' hne').1 r (mf.mp hr).1 |>.2.2.2.2.1;omega
     by_cases hm1:#(G'.filter fun g=>#g.1=1)=0
     · have hge1:∀ g∈G',#g.1=#g.2+1∧1≤#g.2:=fun g hg=>by
        have ⟨he,hg1⟩:=haz g hg;refine ⟨he,?_⟩;by_contra hlt
        exact absurd (cez.mp hm1) (nonempty_iff_ne_empty.mp ⟨g,mf.mpr ⟨hg,by omega⟩⟩)
       have h21:=(wI hM (subset_refl A) hA hinj has hat hax hge1).1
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
      rcases qcp.mp (Nat.pos_of_ne_zero hm1) with ⟨g0,hg0⟩;have ⟨hg0G,hg0c1⟩:=mf.mp hg0
      have hbe:#g0.2=0:=by have:=haz g0 hg0G;omega
      have hbf:∀ g∈G',g=g0:=fun g hg=>by
       by_contra hv
       rcases (hat g hg g0 hg0G hv).1 with ⟨x,hx⟩
       have:=(mem_inter.mp hx).2;rw[cez.mp hbe] at this;exact notMem_empty _ this
      have hbg:#G' =1:=le_antisymm (card_le_one.mpr fun a ha b hb=>(hbf a ha).trans (hbf b hb).symm) (qcp.mpr ⟨g0,hg0G⟩)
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
         exact mf.mpr ⟨mf.mpr ⟨mf.mpr ⟨mem_product.mpr ⟨h2A,h1A⟩,hdis.symm,qcp.mp (by change 0<#r.2;rw[← hlen];exact qcp.mpr hv),hlen.symm,hsum.symm⟩,by show 2≤#r.2;rw[← hlen];exact j⟩,by show #r.2=k;rw[← hlen];exact hc⟩)
        (fun _ _ _ _ h=>Prod.swap_injective h)
        (fun r hr=>by
         rcases mf.mp hr with ⟨hrH,hc⟩;rcases mf.mp hrH with ⟨hrF,j⟩;rcases mf.mp hrF with ⟨hpr,hdis,hv,hlen,hsum⟩;have ⟨h2A,h1A⟩:=mem_product.mp hpr
         exact ⟨r.swap,mf.mpr ⟨mf.mpr ⟨mf.mpr ⟨mem_product.mpr ⟨h1A,h2A⟩,hdis.symm,qcp.mp (by change 0<#r.2;rw[← hlen];exact qcp.mpr hv),hlen.symm,hsum.symm⟩,by show 2≤#r.2;rw[← hlen];exact j⟩,by show #r.2=k;rw[← hlen];exact hc⟩,Prod.swap_swap r⟩)
      have hM3s:=hbl 3;have hM2s:=hbl 2;have hms:=(w0 hA hinj hbA haA hba).trans hm0
      dsimp[M3,M2];rw[hM3s,hM2s];exact hak a b haA hbA hba.symm hms (by omega)
 have hbp:F≤(67 / 256:ℚ) / 4+(1 / 12 - (67 / 256:ℚ) / 4)*(M2:ℚ)∧
  F+((3 / 512:ℚ) / 4)*(M3:ℚ)≤(67 / 256+3 / 512:ℚ) / 4+(1 / 12 - (67 / 256:ℚ) / 4)*(M2:ℚ):=by
  have hl:M2=0∨M2=1:=by omega
  rcases hl with h0 | h1
  · have hm:∀ g∈G,#g.1=#g.2∧2≤#g.1:=fun g hg=>by
     have ⟨he,hg1⟩:=hG_bal g hg;refine ⟨he,?_⟩;by_contra hlt;rw[e] at h0
     exact absurd (cez.mp h0) (nonempty_iff_ne_empty.mp ⟨g,mf.mpr ⟨hg,by omega⟩⟩)
    have ⟨_,hG1,hG2⟩:=wn hM c hA hinj hG_sub hG_cr hG_disp hm;rw[h0,d];rw[← n] at hG2;constructor <;> norm_num at hG1 hG2 ⊢ <;> linarith
  · have hbq:=zf hM c hA hinj hG_sub hG_cr hG_disp hG_bal
    have hac:M3≤1:=by have:=hk;omega
    have hM3q:(M3:ℚ)≤1:=by exact_mod_cast hac
    rw[h1,d];constructor <;> norm_num at hbq ⊢ <;> linarith
 exact ⟨o,hk,hbp.1,hbp.2⟩
lemma wq {M:ℕ} (hM:0< M) {A:Finset (ZMod M)} (hA:IsValidMod A)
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
 have c:Fhi⊆fE A b a:=fsu _ _;have d:=(vc hA hinj hbA haA hba).2.1
 have e:∀ r∈Fprop,r.1⊆A∧r.2⊆A∧Disjoint r.1 r.2:=fun r hr=>by
  have b_:=(vc hA hinj hbA haA hba).1 r (c (mf.mp hr).1);exact ⟨b_.1,b_.2.1,b_.2.2.1⟩
 have h:z3 Fprop:=fun r1 h1 r2 h2 hne=>
  d r1 (c (mf.mp h1).1) r2 (c (mf.mp h2).1) hne
 have k:∀ r∈Fprop,H⊆r.2:=fun r hr=>by
  have ⟨hrH,ht0⟩:=mf.mp hr
  have l:a∉r.2:=by unfold eT at ht0;split_ifs at ht0 <;> first | omega | assumption | exact ⟨‹_›,‹_›⟩
  exact (vL hA hbA haA hba (c hrH)).1.resolve_left l
 have m:=za e h fun r hr=>
  dl.mpr fun x hx1 hxH=>dl.mp (e r hr).2.2 hx1 (k r hr hxH)
 have n: ∑ r∈Fprop,(1:ℚ) / (Nat.choose (2*#r.1 - j) #r.1:ℚ)≤1:=by
  have o:=ze hM sds hA hinj m.2.1 m.2.2;rw[sum_image m.1] at o;refine le_trans (le_of_eq (sum_congr rfl fun r hr=>?_)) o;have hl:=(vc hA hinj hbA haA hba).1 r (c (mf.mp hr).1) |>.2.2.2.2.1;have hc:=csa (k r hr);rw[hHc] at hc
  unfold z5;dsimp only;rw[show #r.1+#(r.2\H)=2*#r.1 - j by omega]
 have p: ∑ r∈Fprop,(1:ℚ) / (4:ℚ)^#r.1≤ Lj:=by
  have q: ∑ r∈Fprop,(1:ℚ) / (4:ℚ)^#r.1=
   (1 / (2:ℚ)^j)* ∑ g∈Fprop.image (fun r=>(r.1,r.2\H)),z4 g:=by
   rw[sum_image m.1,mul_sum];refine sum_congr rfl fun r hr=>?_;have hl:=(vc hA hinj hbA haA hba).1 r (c (mf.mp hr).1) |>.2.2.2.2.1;have hc:=csa (k r hr);rw[hHc] at hc;unfold z4;dsimp only
   have hp:(4:ℚ)^#r.1=(2:ℚ)^(2*#r.1):=by rw[show (4:ℚ)=2^2 by norm_num,← pow_mul]
   rw[hp,show 2*#r.1=j+(#r.1+#(r.2\H)) by omega,pow_add];field_simp
  rw[q];by_cases h1:j=1
  · dsimp[Lj];rw[if_pos h1,h1]
    have hg1: ∑ g∈Fprop.image (fun r=>(r.1,r.2\H)),z4 g≤9 / 32:=
     (wI hM sds hA hinj m.2.1 m.2.2
      (δ:=2*(a - b)+ ∑ x∈H,x)
      (fun g hg=>by
       rcases mi.mp hg with ⟨r,hr,rfl⟩;have hd:=(vc hA hinj hbA haA hba).1 r (c (mf.mp hr).1) |>.2.2.2.1;have hs:=sum_sdiff (k r hr) (f:=id);dsimp[id] at hs ⊢
       linear_combination hd - hs)
      (fun g hg=>by
       rcases mi.mp hg with ⟨r,hr,rfl⟩;have br:=(vc hA hinj hbA haA hba).1 r (c (mf.mp hr).1);have hc:=csa (k r hr);rw[hHc,h1] at hc;have s:=(mf.mp (mf.mp hr).1).2;dsimp only;omega)).2
    norm_num;linarith
  · dsimp[Lj];rw[if_neg h1]
    have t:2≤ j:=by omega
    have o:=ze hM sds hA hinj m.2.1 m.2.2
    have u: ∑ g∈Fprop.image (fun r=>(r.1,r.2\H)),z4 g≤1 / 4:=by
     calc _≤ ∑ g∈Fprop.image (fun r=>(r.1,r.2\H)),(1 / 4:ℚ)*z5 g:=
           sum_le_sum fun g hg=>by
             rw[z7];rcases mi.mp hg with ⟨r,hr,rfl⟩;have hl:=(vc hA hinj hbA haA hba).1 r (c (mf.mp hr).1) |>.2.2.2.2.1;have hc:=csa (k r hr);rw[hHc] at hc
             have hbr:=zc t (by omega:j≤#r.1)
             have hrc:0≤ z5 (r.1,r.2\H):=by unfold z5;positivity
             dsimp only;rw[show #(r.2\H)=#r.1 - j by omega];nlinarith
       _ = (1 / 4:ℚ)* ∑ g∈Fprop.image (fun r=>(r.1,r.2\H)),z5 g:=(mul_sum _ _ _).symm
       _≤1 / 4:=by linarith
    calc (1 / (2:ℚ)^j)* ∑ g∈Fprop.image (fun r=>(r.1,r.2\H)),z4 g
        ≤(1 / (2:ℚ)^j)*(1 / 4):=mul_le_mul_of_nonneg_left u (by positivity)
      _ = 1 / (2:ℚ)^(j+2):=by rw[pow_add];norm_num;ring
 have v:∀ r∈Fend,r.1⊆A∧r.2⊆A∧Disjoint r.1 r.2:=fun r hr=>by
  have b_:=(vc hA hinj hbA haA hba).1 r (c (mf.mp hr).1);exact ⟨b_.1,b_.2.1,b_.2.2.1⟩
 have w:z3 Fend:=fun r1 h1 r2 h2 hne=>
  d r1 (c (mf.mp h1).1) r2 (c (mf.mp h2).1) hne
 have y:=za v w (S:={a}) fun r hr=>
  Finset.disjoint_singleton_right.mpr (vF hA hbA haA hba (c (mf.mp hr).1)).2
 have z:=wI hM sds hA hinj y.2.1 y.2.2
  (δ:=2*(a - b)+a)
  (fun g hg=>by
   rcases mi.mp hg with ⟨r,hr,rfl⟩;have hd:=(vc hA hinj hbA haA hba).1 r (c (mf.mp hr).1) |>.2.2.2.1;have hs:=sum_sdiff (singleton_subset_iff.mpr (mf.mp hr).2) (f:=id);dsimp[id] at hs ⊢;rw[ssn] at hs;linear_combination hd - hs)
  (fun g hg=>by
   rcases mi.mp hg with ⟨r,hr,rfl⟩;have br:=(vc hA hinj hbA haA hba).1 r (c (mf.mp hr).1);have hc:=csa (singleton_subset_iff.mpr (mf.mp hr).2);rw[card_singleton] at hc;have s:=(mf.mp (mf.mp hr).1).2;dsimp only;omega)
 have ha: ∑ r∈Fend,(1:ℚ) / (4:ℚ)^#r.1≤9 / 64:=by
  have q: ∑ r∈Fend,(1:ℚ) / (4:ℚ)^#r.1=
   (1 / 2:ℚ)* ∑ g∈Fend.image (fun r=>(r.1,r.2\{a})),z4 g:=by
   rw[sum_image y.1,mul_sum];refine sum_congr rfl fun r hr=>?_;have hl:=(vc hA hinj hbA haA hba).1 r (c (mf.mp hr).1) |>.2.2.2.2.1;have hc:=csa (singleton_subset_iff.mpr (mf.mp hr).2);rw[card_singleton] at hc;unfold z4;dsimp only
   have hp:(4:ℚ)^#r.1=(2:ℚ)^(2*#r.1):=by rw[show (4:ℚ)=2^2 by norm_num,← pow_mul]
   rw[hp,show 2*#r.1=1+(#r.1+#(r.2\{a})) by omega,pow_add];field_simp
  rw[q];linarith [z.2]
 have hb:#(Fend.filter fun r=>#r.1=2)≤2:=by
  refine le_trans ?_ z.1;refine card_le_card_of_injOn (fun r=>(r.1,r.2\{a}))
   (fun r hr=>by
    rcases mf.mp hr with ⟨hrE,hc2⟩;have hl:=(vc hA hinj hbA haA hba).1 r (c (mf.mp hrE).1) |>.2.2.2.2.1;have hc:=csa (singleton_subset_iff.mpr (mf.mp hrE).2);rw[card_singleton] at hc
    exact mf.mpr ⟨mi2 _ hrE,hc2,by dsimp only;omega⟩)
   (fun r1 h1 r2 h2 heq=>y.1 (mf.mp h1).1 (mf.mp h2).1 heq)
 exact ⟨n,p,ha,hb⟩
lemma z25 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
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
  have q:=card_le_one.mp (vc hA hinj hbA hcA hbc).2.2
   _ (o u1 a1 hu1 ha1 hne1 he1) _ (o u2 a2 hu2 ha2 hne2 he2)
  exact ⟨singleton_injective (congrArg Prod.fst q),singleton_injective (congrArg Prod.snd q)⟩
 have s:∀ {b a:ZMod M},(b,a)∈O01→
  ∃ u v c:ZMod M,u∈A∧v∈A∧c∈A∧
   u≠ b∧u≠ a∧v≠ b∧v≠ a∧u≠ v∧
   c≠ b∧c≠ a∧c≠ u∧
   2*b+v=2*a+u∧2*b+u=2*c+a∧2*c+v=2*u+a∧
   oA A b a={u}∧par (b,a)={b,c}∧
   (c,u)∈O01∪O11∧par (c,u)={b,c}:=by
  intro b a hba_mem;have ⟨hodd,hm0,hj1,hHne⟩:=mf.mp hba_mem;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have t:(b,a)∈O01∪O11:=mem_union_left _ hba_mem;rcases l (b,a) t with ⟨u,c,huA,hcA,hHu,hcb,hca,hcu,hub,hua,hhelp,hpar_ba⟩;rcases ww hA hinj hbA haA hba hm0 with ⟨u0,v,hu0A,hvA,_,_,hvb,hva,hu0v,hsum_m,hHu0,_,_,_,_,_,_,_⟩;have hb:u=u0:=ms.mp (hHu0 (hHu ▸ ms2 u));subst hb;dsimp only at hbA haA hba hHu hcb hca hcu hub hua hhelp hpar_ba hvb hva hsum_m hHu0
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
   have:=card_le_one.mp (vc hA hinj hcA huA hcu).2.2 _ (ccs hi) _ hg
   rw[this]
  have hl:eT c u ({v},{a})=if v=c then 1 else 0:=by
   unfold eT;simp only[ms];by_cases hvc:v=c
   · simp[hvc,hua]
   · simp[hvc,Ne.symm hvc,hua]
  have ho:oA A c u={a}:=by
   refine eq_singleton_iff_unique_mem.mpr ⟨hf,fun w hw=>?_⟩;have hE1:=(vL hA hcA huA hcu (mf.mp hg).1).1;rcases hE1 with j | hat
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
      rcases (vL hA huA hcA hcu.symm hy).1 with hc_in | hat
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
  rcases z1c (M:=M) with ⟨k,hk⟩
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
    intro b0 a0 u0 v0 hb0 ha0 g hm0' hH0 hu0 hv0 hu0b hu0a hv0b hv0a hu0v0 hsm0 ⟨r,hr,hrc2⟩;rcases ww hA hinj hb0 ha0 g hm0' with ⟨u1,v1,hu1A,hv1A,_,_,_,_,hu1v1,hsm1,hHu1,hmem0,_,_,_,_,_,_⟩;have hbk:u0=u1:=ms.mp (hHu1 (hH0 ▸ ms2 u0));subst hbk;have hbl:v0=v1:=(n hb0 ha0 g hv0 hu0 hu0v0.symm hsm0 hv1A hu0 hu1v1.symm hsm1).1;subst hbl;have mr:=hmem0 r hr;have ⟨hrF,_⟩:=mf.mp hr;have br:=(vc hA hinj hb0 ha0 g).1 r hrF
    have hbm:a0∈r.2:=by
     rcases (vL hA hb0 ha0 g hrF).1 with h | hat
     · exact h
     · exact absurd (hat (hH0 ▸ ms2 u0)) mr.2.2.1
    have hce:#(r.1.erase u0)=1:=by rw[cem mr.1,hrc2]
    rcases ce1.mp hce with ⟨x,hx⟩;have hx1:x∈r.1:=qme (hx ▸ ms2 x);have hxu:x≠ u0:=(me.mp (hx ▸ ms2 x)).1;have hxa:x≠ a0:=fun h=>(vF hA hb0 ha0 g hrF).2 (h ▸ hx1);have hxv:x≠ v0:=fun h=>dl.mp br.2.2.1 hx1 (h ▸ mr.2.1);have hbs:r.2={v0,a0}:=(eq_of_subset_of_card_le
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
     rw[dif_pos ⟨_,hbx⟩];rw[card_le_one.mp (vc hA hinj hcA huA hcu).2.2 _ (ccs ⟨_,hbx⟩) _ hbx];unfold eT;simp[h,hua]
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
    exact hub (singleton_injective (congrArg Prod.fst (card_le_one.mp (vc hA hinj hbA hcA hcb.symm).2.2 _ hcm _ hcl)))
   rcases hk (c - b) h6cb h2cb h3cb with hpos | hneg
   · exact mi.mpr ⟨(c,b),mf.mpr ⟨mo.mpr ⟨hcA,hbA,hcb⟩,hpos⟩,
      by rw[hpar_ba,pair_comm]⟩
   · exact mi.mpr ⟨(b,c),mf.mpr ⟨mo.mpr ⟨hbA,hcA,hcb.symm⟩,by linear_combination -hneg⟩,
      hpar_ba.symm⟩
  exact (clc hbf).trans (Finset.card_image_le.trans (wD hA hinj k))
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
def vE {M:ℕ} (A:Finset (ZMod M)) (s:ℕ) (m:ZMod M→ℕ):Prop:=
 (∀ x,x∉A→ m x=0)∧ ∑ x∈A,m x=s
def vq {M:ℕ} (A:Finset (ZMod M)) (m:ZMod M→ℕ):ZMod M:=
 ∑ x∈A,(m x:ZMod M)*x
noncomputable def vy {M:ℕ} [NeZero M] (A:Finset (ZMod M)) (s:ℕ):Finset (ZMod M):=
 (univ:Finset (ZMod M)).filter fun z=>∃ m,vE A s m∧vq A m=z
noncomputable def vb {M:ℕ} [NeZero M] (A:Finset (ZMod M)) (s:ℕ):Finset (ZMod M):=
 (univ:Finset (ZMod M)).filter fun z=>∃ m,vE A s m∧(∃ b∈A,2≤ m b)∧vq A m=z
def vY {M:ℕ} (A:Finset (ZMod M)) (s:ℕ):Finset (ZMod M):=
 (A.powersetCard s).image fun W=> ∑ x∈W,x
noncomputable def pL {M:ℕ} (A:Finset (ZMod M)) (s:ℕ) (z:ZMod M):Finset (ZMod M):=
 A.filter fun b=>∃ V∈(A.erase b).powersetCard (s - 2),2*b+ ∑ x∈V,x=z
noncomputable def tL {M:ℕ} (A:Finset (ZMod M)) (s:ℕ) (z:ZMod M):Finset (ZMod M):=
 A.filter fun b=>∃ V∈A.powersetCard (s - 2),b∈V∧2*b+ ∑ x∈V,x=z
def vh {M:ℕ} (A:Finset (ZMod M)) (a:ZMod M) (s:ℕ) (z:ZMod M):Prop:=
 ∃ m,vE A s m∧1≤ m a∧vq A m=z
def vz {M:ℕ} (W:Finset (ZMod M)):ZMod M→ℕ:=fun x=>if x∈W then 1 else 0
def vI {M:ℕ} (m:ZMod M→ℕ) (a:ZMod M):ZMod M→ℕ:=
 fun x=>if x=a then m x - 1 else m x
def vC {M:ℕ} (m:ZMod M→ℕ) (a:ZMod M):ZMod M→ℕ:=
 fun x=>if x=a then m x+1 else m x
lemma wh {M:ℕ} {A W:Finset (ZMod M)} (hWA:W⊆A) :
 vE A #W (vz W):=
 ⟨fun x hx=>if_neg (fun h=>hx (hWA h)),by
  unfold vz;rw[sbl,Nat.cast_id];congr 1;ext x;simp only[mf,ari];exact fun h=>hWA h⟩
lemma wc {M:ℕ} {A W:Finset (ZMod M)} (hWA:W⊆A) :
 vq A (vz W)= ∑ x∈W,x:=by
 unfold vq vz
 calc ∑ x∈A,((if x∈W then 1 else 0:ℕ):ZMod M)*x
     = ∑ x∈A,if x∈W then x else 0:=sum_congr rfl fun x _ => by split_ifs <;> simp
   _ = ∑ x∈A.filter (·∈W),x:=(sum_filter _ _).symm
   _ = ∑ x∈W,x:=by congr 1;ext x;simp only[mf,ari];exact fun h=>hWA h
lemma wC {M:ℕ} {A:Finset (ZMod M)} {s:ℕ} {m:ZMod M→ℕ} {a:ZMod M}
 (hm:vE A s m) (ha:a∈A) (h1:1≤ m a) :
 vE A (s - 1) (vI m a):=
 ⟨fun x hx=>by unfold vI;split_ifs with h;exact absurd (h ▸ ha) hx;exact hm.1 x hx,by
  have b:=as2 A (vI m a) ha;have c:=as2 A m ha;have d: ∑ x∈A.erase a,vI m a x= ∑ x∈A.erase a,m x:=
   sum_congr rfl fun x hx=>if_neg (ne_of_mem_erase hx)
  have e:vI m a a=m a - 1:=if_pos rfl;have f:=hm.2;rw[← b,e,d];rw[← c] at f;omega⟩
lemma wr {M:ℕ} {A:Finset (ZMod M)} {m:ZMod M→ℕ} {a:ZMod M}
 (ha:a∈A) (h1:1≤ m a) :
 vq A (vI m a)+a=vq A m:=by
 unfold vq;have b:=as2 A (fun x=>(vI m a x:ZMod M)*x) ha;have c:=as2 A (fun x=>(m x:ZMod M)*x) ha;have d: ∑ x∈A.erase a,(vI m a x:ZMod M)*x= ∑ x∈A.erase a,(m x:ZMod M)*x:=
  sum_congr rfl fun x hx=>by simp[vI,ne_of_mem_erase hx]
 have e:(vI m a a:ZMod M)=(m a:ZMod M) - 1:=by
  simp[vI,Nat.cast_sub h1]
 rw[← b,← c,d,e];ring
lemma wF {M:ℕ} {A:Finset (ZMod M)} {s:ℕ} {m:ZMod M→ℕ} {a:ZMod M}
 (hm:vE A s m) (ha:a∈A) :
 vE A (s+1) (vC m a):=
 ⟨fun x hx=>by unfold vC;split_ifs with h;exact absurd (h ▸ ha) hx;exact hm.1 x hx,by
  have b:=as2 A (vC m a) ha;have c:=as2 A m ha;have d: ∑ x∈A.erase a,vC m a x= ∑ x∈A.erase a,m x:=
   sum_congr rfl fun x hx=>if_neg (ne_of_mem_erase hx)
  have e:=hm.2;rw[← b,show vC m a a=m a+1 from if_pos rfl,d];rw[← c] at e;omega⟩
lemma wH {M:ℕ} {A:Finset (ZMod M)} {m:ZMod M→ℕ} {a:ZMod M} (ha:a∈A) :
 vq A (vC m a)=vq A m+a:=by
 unfold vq;have b:=as2 A (fun x=>(vC m a x:ZMod M)*x) ha;have c:=as2 A (fun x=>(m x:ZMod M)*x) ha;have d: ∑ x∈A.erase a,(vC m a x:ZMod M)*x= ∑ x∈A.erase a,(m x:ZMod M)*x:=
  sum_congr rfl fun x hx=>by simp[vC,ne_of_mem_erase hx]
 rw[← b,← c,d,show vC m a a=m a+1 from if_pos rfl,nca,Nat.cast_one];ring
def vv {M:ℕ} (b:ZMod M) (V:Finset (ZMod M)):ZMod M→ℕ:=
 fun x=>(if x=b then 2 else 0)+(if x∈V then 1 else 0)
lemma vJ {M:ℕ} {A V:Finset (ZMod M)} {b:ZMod M} (hb:b∈A) (hVA:V⊆A) :
 vE A (#V+2) (vv b V)∧2≤ vv b V b∧vq A (vv b V)=2*b+ ∑ x∈V,x:=by
 refine ⟨⟨fun x hx=>by unfold vv;simp[show x≠ b from fun h=>hx (h ▸ hb),show x∉V from fun h=>hx (hVA h)],by
  unfold vv;rw[sad,show ∑ x∈A,(if x=b then 2 else 0)=2 by simp[hb],
   show (∑ x∈A,if x∈V then 1 else 0)=#V from (wh hVA).2];omega⟩,by unfold vv;simp,by
  unfold vq vv
  have: ∑ x∈A,(((if x=b then 2 else 0)+(if x∈V then 1 else 0):ℕ):ZMod M)*x=
   (∑ x∈A,if x=b then (2:ZMod M)*x else 0)+vq A (vz V):=by
   unfold vq vz;rw[← sad]
   exact sum_congr rfl fun x _ => by push_cast;split_ifs <;> ring
  rw[this,show (∑ x∈A,if x=b then (2:ZMod M)*x else 0)=2*b by simp[hb],wc hVA]⟩
lemma wy {M:ℕ} {A W:Finset (ZMod M)} (hA:IsValidMod A) (hWA:W⊆A)
 {m:ZMod M→ℕ} (hm:vE A #W m) {b:ZMod M} (hb:b∈A) (h2:2≤ m b)
 (hs:vq A m= ∑ x∈W,x):False:=by
 have:=z1 hA hWA m hm.2 hs b hb
 split_ifs at this <;> omega
lemma wL {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A) {s:ℕ}
 {m1 m2:ZMod M→ℕ} (h1:vE A s m1) (h2:vE A (#A - s) m2)
 (hsle:s≤#A) (hsum:vq A m1+vq A m2= ∑ x∈A,x) :
 ∀ x∈A,m1 x+m2 x=1:=by
 refine hA (fun x=>m1 x+m2 x) ?_ ?_
 · rw[sad,h1.2,h2.2];omega
 · calc ∑ x∈A,((m1 x+m2 x:ℕ):ZMod M)*x
       =vq A m1+vq A m2:=by
           unfold vq;rw[← sad]
           exact sum_congr rfl fun x _ => by push_cast;ring
     _ = ∑ x∈A,x:=hsum
lemma wK {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A) (s:ℕ) :
 vy A s=vY A s∪vb A s∧
 Disjoint (vY A s) (vb A s)∧
 #(vY A s)=Nat.choose #A s∧
 #(vy A s)=Nat.choose #A s+#(vb A s):=by
 have a:vy A s=vY A s∪vb A s:=by
  ext z;simp only[vy,vY,vb,mf,mem_univ,true_and,mu,mi,qmp]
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
      · rw[← hz];unfold vq
        calc ∑ x∈W,x= ∑ x∈A,if x∈W then x else 0:=by rw[← sum_filter];refine sum_congr ?_ fun _ _ => rfl;ext x;simp only[mf];exact ⟨fun h=>⟨c h,h⟩,fun h=>h.2⟩
          _ = ∑ x∈A,(m x:ZMod M)*x:=sum_congr rfl fun x hx=>by rw[d x hx];split_ifs <;> simp
  · rintro (⟨W,⟨c,hWc⟩,rfl⟩ | ⟨m,hm,_,hz⟩)
    · exact ⟨vz W,by rw[← hWc];exact wh c,wc c⟩
    · exact ⟨m,hm,hz⟩
 have f:Disjoint (vY A s) (vb A s):=
  dl.mpr fun z h1 h2=>by
   rcases mi.mp h1 with ⟨W,hWp,rfl⟩;rcases (mf.mp h2).2 with ⟨m,hm,⟨b,hbA,h2b⟩,hz⟩;have ⟨c,hWc⟩:=qmp.mp hWp;exact wy hA c (hWc ▸ hm) hbA h2b hz
 have g:#(vY A s)=Nat.choose #A s:=by
  rw[vY,card_image_of_injOn,card_powersetCard];intro W1 h1 W2 h2 hs;have ⟨h1A,h1c⟩:=qmp.mp h1;have ⟨h2A,h2c⟩:=qmp.mp h2;have j:=z1 hA h2A (vz W1)
   (by rw[(wh h1A).2,h1c,h2c]) (by change vq A (vz W1)=_;rw[wc h1A];exact hs)
  ext x;by_cases hx:x∈A
  · have h:=j x hx;unfold vz at h;split_ifs at h <;> first | exact iff_of_true ‹_› ‹_› | exact iff_of_false ‹_› ‹_› | omega
  · exact ⟨fun h=>absurd (h1A h) hx,fun h=>absurd (h2A h) hx⟩
 refine ⟨a,f,g,?_⟩;rw[a,cud f,g]
lemma z3a {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A) {s:ℕ} (hs:s≤#A) :
 #(vb A s)+#(vb A (#A - s))+Nat.choose #A s≤ M:=by
 let σ:= ∑ x∈A,x
 let Cset:=(vy A (#A - s)).image fun z=>σ - z
 have a:Disjoint (vb A s) Cset:=
  dl.mpr fun z h1 h2=>by
   rcases (mf.mp h1).2 with ⟨m1,hm1,⟨b,hbA,h2b⟩,hz1⟩;rcases mi.mp h2 with ⟨w,hw,hzw⟩;rcases (mf.mp hw).2 with ⟨m2,hm2,hz2⟩
   have hall:=wL hA hm1 hm2 hs (by rw[hz1,hz2];linear_combination -hzw) b hbA
   omega
 have c:#Cset=#(vy A (#A - s)):=
  card_image_of_injective _ (fun x y h=>by linear_combination -h)
 have d:#(vb A s)+#Cset≤ M:=by
  rw[← cud a];exact (card_le_univ _).trans_eq (ZMod.card M)
 rw[c,(wK hA (#A - s)).2.2.2,Nat.choose_symm hs] at d;omega
lemma vW {M:ℕ} {A:Finset (ZMod M)} {s:ℕ} {z b:ZMod M} :
 b∈pL A s z↔b∈A∧∃ V∈(A.erase b).powersetCard (s - 2),2*b+ ∑ x∈V,x=z:=by
 classical
 simp only[pL,mf]
lemma wE {M:ℕ} {A:Finset (ZMod M)} {s:ℕ} {z b:ZMod M} :
 b∈tL A s z↔b∈A∧∃ V∈A.powersetCard (s - 2),b∈V∧2*b+ ∑ x∈V,x=z:=by
 classical
 simp only[tL,mf]
lemma z3d {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {s:ℕ} (n:2≤ s) {z:ZMod M} :
 (∀ b∈pL A s z,∀ V∈(A.erase b).powersetCard (s - 2),
  2*b+ ∑ x∈V,x=z→∀ b' ∈pL A s z,b' ∉V)∧
 (2≤#(pL A s z)→#(pL A s z)≤#A - (s - 1)):=by
 have a:∀ b∈pL A s z,∀ V∈(A.erase b).powersetCard (s - 2),
  2*b+ ∑ x∈V,x=z→∀ b' ∈pL A s z,b' ∉V:=by
  intro b hb V hV hz b' hb' hb'V;have ⟨hbA,_⟩:=vW.mp hb;have ⟨hb'A,V',hV',hz' ⟩:=vW.mp hb';have ⟨hVE,hVc⟩:=qmp.mp hV;have ⟨hV'E,hV'c⟩:=qmp.mp hV';have c:b≠ b':=fun h=>(me.mp (hVE hb'V)).1 h.symm;have d:V⊆A:=hVE.trans (es _ _);have e:V' ⊆A:=hV'E.trans (es _ _);by_cases ha:b∈V'
  ·
   have f:insert b (V.erase b')⊆A:=is2 hbA ((es _ _).trans d);have g:insert b' (V'.erase b)⊆A:=is2 hb'A ((es _ _).trans e);have j:b∉V.erase b':=fun h=>(me.mp (hVE (qme h))).1 rfl;have k:b' ∉V'.erase b:=fun h=>(me.mp (hV'E (qme h))).1 rfl;have l:=cem hb'V;have hc2:=cem ha;have m:=as2 V id hb'V;dsimp[id] at m;have n:=as2 V' id ha;dsimp[id] at n;have o:=z1 hA g (vz (insert b (V.erase b')))
    (by rw[(wh f).2,cin j,cin k];omega)
    (by change vq A (vz (insert b (V.erase b')))=_;rw[wc f,sum_insert j,sum_insert k];linear_combination hz - hz' +m - n)
   have p:=o b hbA;unfold vz at p;simp only[mem_insert_self,itt] at p;simp only[mn,me,c,false_or,ne_eq,not_true_eq_false,false_and,itf] at p;omega
  ·
   have g:insert b' V' ⊆A:=is2 hb'A e;have q:b' ∉V':=fun h=>(me.mp (hV'E h)).1 rfl;have l:=cem hb'V;have m:=as2 V id hb'V;dsimp[id] at m;have ⟨hw,h2b,hws⟩:=vJ hbA (show V.erase b' ⊆A from (es _ _).trans d)
   exact wy hA g (by rw[cin q];rw[l] at hw;convert hw using 1;have:=qcp.mpr ⟨b',hb'V⟩;omega)
    hbA h2b (by rw[hws,sum_insert q];linear_combination hz - hz' +m)
 refine ⟨a,fun hge2=>?_⟩
 rcases one_lt_card.mp (by omega:1<#(pL A s z)) with ⟨b1,hb1,b2,hb2,hne⟩;have ⟨hb1A,V1,hV1,hz1⟩:=vW.mp hb1;have ⟨hb2A,V2,hV2,hz2⟩:=vW.mp hb2;have r:V1⊆A\pL A s z:=fun x hx=>msd.mpr
  ⟨qme ((qmp.mp hV1).1 hx),fun hxp=>a b1 hb1 V1 hV1 hz1 x hxp hx⟩
 have t:V2⊆A\pL A s z:=fun x hx=>msd.mpr
  ⟨qme ((qmp.mp hV2).1 hx),fun hxp=>a b2 hb2 V2 hV2 hz2 x hxp hx⟩
 have u:V1≠ V2:=fun h=>by
  rw[h] at hz1;exact hne (hinj hb1A hb2A (by linear_combination hz1 - hz2))
 have v:(V2\V1).Nonempty:=by
  by_contra he;rw[nne2,sdiff_eq_empty_iff_subset] at he
  exact u (eq_of_subset_of_card_le he (by rw[(qmp.mp hV1).2,(qmp.mp hV2).2])).symm
 rcases v with ⟨w,hw⟩;have y:=clc (is2 (t (msd.mp hw).1) r);rw[cin (msd.mp hw).2,(qmp.mp hV1).2,
  card_sdiff_of_subset (fun x hx=>(vW.mp hx).1)] at y
 omega
lemma vH {M:ℕ} {A V1 V2:Finset (ZMod M)} (hA:IsValidMod A)
 (h1:V1⊆A) (h2:V2⊆A) (hc:#V1=#V2) (hs: ∑ x∈V1,x= ∑ x∈V2,x):V1=V2:=by
 have a:=z1 hA h2 (vz V1) (by rw[(wh h1).2,hc])
  (by change vq A (vz V1)=_;rw[wc h1];exact hs)
 ext x;by_cases hx:x∈A
 · have h:=a x hx;unfold vz at h;split_ifs at h <;> first | exact iff_of_true ‹_› ‹_› | exact iff_of_false ‹_› ‹_› | omega
 · exact ⟨fun h=>absurd (h1 h) hx,fun h=>absurd (h2 h) hx⟩
lemma wQ {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {s:ℕ} (hq:2≤ s) {z:ZMod M}
 (hx1:1≤#(pL A s z)) :
 (s - 2)+#(pL A s z)+(if 2≤#(pL A s z)+#(tL A s z) then 1 else 0)≤
 #(A.filter fun a=>vh A a s z):=by
 set P:=pL A s z
 set T:=tL A s z
 have c:Disjoint P T:=dl.mpr fun b hbP hbT=>by
  have ⟨hbA,V,hV,hz⟩:=vW.mp hbP;have ⟨_,W,hW,hbW,hzw⟩:=wE.mp hbT;have d:=vH hA ((qmp.mp hV).1.trans (es _ _))
   (qmp.mp hW).1 (by rw[(qmp.mp hV).2,(qmp.mp hW).2])
   (by linear_combination hz - hzw)
  exact (me.mp ((qmp.mp hV).1 (d ▸ hbW))).1 rfl
 rcases qcp.mp hx1 with ⟨b0,hb0⟩;have ⟨hb0A,V0,hV0,hz0⟩:=vW.mp hb0;have e:V0⊆A:=(qmp.mp hV0).1.trans (es _ _);have f:#V0=s - 2:=(qmp.mp hV0).2;have g:=(z3d hA hinj hq (z:=z)).1;have j:Disjoint P V0:=dl.mpr fun b hb hV=>g b0 hb0 V0 hV0 hz0 b hb hV
 have k:P∪V0⊆A.filter fun a=>vh A a s z:=fun a ha=>by
  rcases mu.mp ha with haP | haV
  · have ⟨haA,Va,hVa,hza⟩:=vW.mp haP;have l:=(qmp.mp hVa).1.trans (es _ _);have ⟨hw,h2a,hws⟩:=vJ haA l
    exact mf.mpr ⟨haA,vv a Va,by rw[(qmp.mp hVa).2,show s - 2+2=s by omega] at hw;exact hw,by omega,hws.trans hza⟩
  · have ⟨hw,_,hws⟩:=vJ hb0A e
    exact mf.mpr ⟨e haV,vv b0 V0,by rw[f,show s - 2+2=s by omega] at hw;exact hw,by unfold vv;simp[haV],hws.trans hz0⟩
 split_ifs with hge2
 · have m:∃ b1∈P∪T,b1≠ b0:=by
    have hc:#(P∪T)=#P+#T:=cud c
    rcases one_lt_card.mp (by omega:1<#(P∪T)) with ⟨x,hx,y,hy,hxy⟩;by_cases hx0:x=b0
    · exact ⟨y,hy,fun h=>hxy (hx0.trans h.symm)⟩
    · exact ⟨x,hx,hx0⟩
   rcases m with ⟨b1,hb1,hb10⟩
   have n:∃ w∈A,vh A w s z∧w∉P∪V0:=by
    have o:∃ V1⊆A,#V1=s - 2∧2*b1+ ∑ x∈V1,x=z∧b1∈A∧(∀ p∈P,p∉V1∨b1∈T):=by
     rcases mu.mp hb1 with hP | hT
     · have ⟨hA1,V1,hV1,hz1⟩:=vW.mp hP
       exact ⟨V1,(qmp.mp hV1).1.trans (es _ _),
        (qmp.mp hV1).2,hz1,hA1,fun p hp=>oL (g b1 hP V1 hV1 hz1 p hp)⟩
     · have ⟨hA1,V1,hV1,_,hz1⟩:=wE.mp hT;exact ⟨V1,(qmp.mp hV1).1,(qmp.mp hV1).2,hz1,hA1,fun _ _ => oR hT⟩
    rcases o with ⟨V1,hV1A,hV1c,hz1,hb1A,_⟩
    have q:V1≠ V0:=fun h=>by rw[h] at hz1;exact hb10 (hinj hb1A hb0A (by linear_combination hz1 - hz0))
    have r:(V1\V0).Nonempty:=by
     by_contra he;rw[nne2,sdiff_eq_empty_iff_subset] at he
     exact q (eq_of_subset_of_card_le he (by rw[f,hV1c]))
    rcases r with ⟨w,hw⟩;have t:=(msd.mp hw).1;have u:=(msd.mp hw).2
    have v:w∉P:=fun hwP=>by
     rcases mu.mp hb1 with h1P | h1T
     · have ⟨_,V1',hV1',hz1' ⟩:=vW.mp h1P;have heq:=vH hA hV1A ((qmp.mp hV1').1.trans (es _ _))
        (by rw[hV1c,(qmp.mp hV1').2]) (by linear_combination hz1 - hz1')
       exact g b1 h1P V1' hV1' hz1' w hwP (heq ▸ t)
     · have ⟨hwA,Vw,hVw,hzw⟩:=vW.mp hwP
       have hf:=(qmp.mp hVw).1.trans (es _ _);have hg:w∉Vw:=fun h=>(me.mp ((qmp.mp hVw).1 h)).1 rfl;have hh:w≠ b1:=fun h=>dl.mp c hwP (h ▸ h1T);by_cases hac:b1∈Vw
       · have hS1A:insert b1 (V1.erase w)⊆A:=is2 hb1A ((es _ _).trans hV1A);have hi:insert w (Vw.erase b1)⊆A:=is2 hwA ((es _ _).trans hf);have ⟨_,V1t,hV1t,hb1V1t,hzt⟩:=wE.mp h1T;have hj:V1=V1t:=vH hA hV1A (qmp.mp hV1t).1
          (by rw[hV1c,(qmp.mp hV1t).2]) (by linear_combination hz1 - hzt)
         have hk:b1∈V1:=hj ▸ hb1V1t;have hl:b1∈V1.erase w:=me.mpr ⟨hh.symm,hk⟩;have hm:=cem t;have hc2:=cem hac;have ho:=as2 V1 id t;dsimp[id] at ho;have hq:=as2 Vw id hac;dsimp[id] at hq;have hr:(V1.erase w).erase b1⊆A:=((es _ _).trans (es _ _)).trans hV1A
         exact wy hA hi (by
          have:#(V1.erase w)=#(Vw.erase b1):=by rw[hm,hc2,hV1c,(qmp.mp hVw).2]
          have hs:#(insert w (Vw.erase b1))=#(V1.erase w)+1:=by rw[cin (fun h=>hg (qme h)),this]
          have hm1:vE A (#(V1.erase w)+1) (vv b1 ((V1.erase w).erase b1)):=by
           have hce:=cem hl;have hp:=(vJ hb1A hr).1
           rw[hce] at hp;have:=qcp.mpr ⟨b1,hl⟩;convert hp using 1;omega
          rw[hs];exact hm1)
          hb1A (by unfold vv;simp) (by
           rw[(vJ hb1A hr).2.2,sum_insert (fun h=>hg (qme h))];have hsb:=as2 (V1.erase w) id hl;dsimp[id] at hsb
           linear_combination hz1 - hzw+ho+hsb - hq)
       · have ⟨hw1,h2b1,hws⟩:=vJ hb1A (show V1.erase w⊆A from (es _ _).trans hV1A);have hm:=cem t;have ho:=as2 V1 id t;dsimp[id] at ho;exact wy hA (is2 hwA hf)
          (by rw[cin hg,(qmp.mp hVw).2];convert hw1 using 1;rw[hm,hV1c];have:=qcp.mpr ⟨w,t⟩;omega)
          hb1A h2b1 (by rw[hws,sum_insert hg];linear_combination hz1 - hzw+ho)
    have ⟨hw1,_,hws⟩:=vJ hb1A hV1A
    exact ⟨w,hV1A t,⟨vv b1 V1,by rw[hV1c,show s - 2+2=s by omega] at hw1;exact hw1,by unfold vv;simp[t],hws.trans hz1⟩,
     fun hu=>(mu.mp hu).elim v u⟩
   rcases n with ⟨w,hwA,hwU,hw_out⟩;have hc:=clc (is2 (mf.mpr ⟨hwA,hwU⟩) k);rw[cin hw_out,cud j,f] at hc;omega
 · have hc:=clc k;rw[cud j,f] at hc;omega
lemma z40 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A) {s:ℕ} (hs2:2≤ s) (hsn:s≤#A) :
 ∑ z∈vb A s,#(A.filter fun a=>¬ vh A a s z)+#A*Nat.choose (#A - 1) (s - 2)+#A*#(vb A (s - 1))=
 #A*#(vb A s):=by
 have b:∀ a∈A,#((vy A s).filter fun z=>vh A a s z)=#(vy A (s - 1)):=by
  intro a ha
  have c:(vy A s).filter (fun z=>vh A a s z)=(vy A (s - 1)).image (fun w=>w+a):=by
   ext z;simp only[mf,mi,vy,mem_univ,true_and]
   constructor
   · rintro ⟨_,m,hm,h1,hz⟩
     exact ⟨vq A (vI m a),⟨vI m a,wC hm ha h1,rfl⟩,by rw[wr ha h1,hz]⟩
   · rintro ⟨w,⟨m,hm,hw⟩,hz⟩;have d:=wF hm ha
     rw[show s - 1+1=s by omega] at d
     have e:vq A (vC m a)=z:=by rw[wH ha,hw,hz]
     exact ⟨⟨vC m a,d,e⟩,vC m a,d,by unfold vC;simp,e⟩
  rw[c,card_image_of_injective _ (fun x y h=>add_right_cancel h)]
 have f: ∑ z∈vy A s,#(A.filter fun a=>vh A a s z)=#A*#(vy A (s - 1)):=by
  simp_rw[card_filter];rw[sum_comm]
  calc ∑ a∈A,∑ z∈vy A s,(if vh A a s z then 1 else 0)
      = ∑ a∈A,#((vy A s).filter fun z=>vh A a s z):=sum_congr rfl fun a _ => by rw[card_filter]
    _ = ∑ _a∈A,#(vy A (s - 1)):=sum_congr rfl b
    _ = #A*#(vy A (s - 1)):=by rw[sct,smul_eq_mul]
 have g: ∑ z∈vy A s,#(A.filter fun a=>¬ vh A a s z)+#A*#(vy A (s - 1))=#A*#(vy A s):=by
  rw[← f,← sad]
  calc ∑ z∈vy A s,(#(A.filter fun a=>¬ vh A a s z)+#(A.filter fun a=>vh A a s z))
      = ∑ _z∈vy A s,#A:=sum_congr rfl fun z _ => by
          have:=card_filter_add_card_filter_not (s:=A) (p:=fun a=>vh A a s z);rw[add_comm] at this;exact this
    _ = #A*#(vy A s):=by rw[sct,smul_eq_mul,mul_comm]
 have ⟨hSq,hdisj,hsub_c,hSc⟩:=wK hA s;have j:=(wK hA (s - 1)).2.2.2;rw[hSq,sum_union hdisj] at g
 have k: ∑ z∈vY A s,#(A.filter fun a=>¬ vh A a s z)=(#A - s)*Nat.choose #A s:=by
  rw[vY,sum_image]
  · calc ∑ W∈A.powersetCard s,#(A.filter fun a=>¬ vh A a s (∑ x∈W,x))
        = ∑ _W∈A.powersetCard s,(#A - s):=sum_congr rfl fun W hW=>by
            have ⟨hWA,hWc⟩:=qmp.mp hW
            have hf:(A.filter fun a=>¬ vh A a s (∑ x∈W,x))=A\W:=by
              ext a;simp only[mf,msd]
              constructor
              · rintro ⟨haA,hn⟩;refine ⟨haA,fun haW=>hn ⟨vz W,hWc ▸ wh hWA,by unfold vz;simp[haW],wc hWA⟩⟩
              · rintro ⟨haA,ha_nW⟩;refine ⟨haA,fun ⟨m,hm,h1,hz⟩=>?_⟩
                have:=z1 hA hWA m (by rw[hm.2,hWc]) hz a haA
                simp[ha_nW] at this;omega
            rw[hf,card_sdiff_of_subset hWA,hWc]
      _ = (#A - s)*Nat.choose #A s:=by rw[sct,card_powersetCard,smul_eq_mul,mul_comm]
  · intro W1 h1 W2 h2 hs;exact vH hA (qmp.mp h1).1 (qmp.mp h2).1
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
lemma z41 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 {k:ℕ} (hk1:1≤ k) (hkn:k≤#A - 1)
 {V:Finset (ZMod M)} (hV:V∈((A.erase b).erase a).powersetCard (k - 1))
 (hu1:vh A a (k+1) (2*b+ ∑ x∈V,x))
 (hu2:vh A b (#A - k+1) (2*a+ ∑ x∈((A.erase b).erase a)\V,x)) :
 z0 A (insert b V) b a=true:=by
 let E:=(A.erase b).erase a
 have ⟨hVE,hVc⟩:=qmp.mp hV;have c:E⊆A:=(es _ _).trans (es _ _);rcases hu1 with ⟨m1,hm1,ha1,hz1⟩;rcases hu2 with ⟨m2,hm2,hb2,hz2⟩
 let m1':=vI m1 a
 let m2':=vI m2 b
 have d:vE A k m1':=by have:=wC hm1 haA ha1;simpa using this
 have e:vE A (#A - k) m2':=by have:=wC hm2 hbA hb2;simpa using this
 have f: ∑ x∈V,x+ ∑ x∈E\V,x= ∑ x∈E,x:=by rw[← sum_union disjoint_sdiff_self_right,Finset.union_sdiff_of_subset hVE]
 have g:a+b+ ∑ x∈E,x= ∑ x∈A,x:=by
  have h1:=as2 A id hbA;have h2:=as2 (A.erase b) id (me.mpr ⟨hba.symm,haA⟩);dsimp[id] at h1 h2;linear_combination h1+h2
 have j:vq A m1' +vq A m2' = ∑ x∈A,x:=by
  have s1:=wr haA ha1;have s2:=wr hbA hb2
  linear_combination s1+s2+hz1+hz2+f+g
 have l:=wL hA d e (by omega) j
 let S:=A.filter fun x=>m1' x=1
 have m:S⊆A:=fsu _ _
 have n:∀ x∈A,m1' x=vz S x:=fun x hx=>by
  have:=l x hx;unfold vz;simp only[S,mf,hx,true_and];split_ifs <;> omega
 have o:#S=k:=by
  have:=sum_congr rfl n
  rw[show ∑ x∈A,vz S x=#S from (wh m).2] at this;exact this.symm.trans d.2
 have p: ∑ x∈S,x=vq A m1':=by
  rw[← wc m];unfold vq
  exact sum_congr rfl fun x hx=>by rw[n x hx]
 have q:2*b+ ∑ x∈V,x=a+ ∑ x∈S,x:=by rw[p];linear_combination -wr haA ha1 - hz1
 have r:a∈S:=by
  by_contra hna
  have s:b∉V:=fun h=>(me.mp (qme (hVE h))).1 rfl;have ⟨hw,h2b,hws⟩:=vJ hbA (hVE.trans c);exact wy hA (is2 haA m)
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
lemma z42 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 {b a:ZMod M} (haA:a∈A)
 {V W:Finset (ZMod M)} (hVE:V⊆(A.erase b).erase a) (hWE:W⊆(A.erase b).erase a)
 (hWc:#W=#V) (hsum:2*b+ ∑ x∈V,x=2*a+ ∑ x∈W,x)
 {u:ZMod M} (hu:u∈V\W) :
 ¬ vh A a (#V+1) (2*b+ ∑ x∈V.erase u,x):=by
 rintro ⟨m,hm,ha1,hz⟩
 have c:(A.erase b).erase a⊆A:=(es _ _).trans (es _ _);have d:=(msd.mp hu).1;have e:=(msd.mp hu).2;have f:a∉W:=fun h=>(me.mp (hWE h)).1 rfl;have g:u≠ a:=(me.mp (hVE d)).1
 have j:u∉insert a W:=by simp[g,e]
 let L:=vI m a
 have hL:vE A #V L:=by have:=wC hm haA ha1;simpa using this
 let m':=vC L u
 have k:vE A (#V+1) m':=wF hL (c (hVE d));have hS:insert a W⊆A:=is2 haA (hWE.trans c)
 have l:#(insert a W)=#V+1:=by rw[cin f,hWc]
 have n:=as2 V id d;dsimp[id] at n
 have o:vq A m' = ∑ x∈insert a W,x:=by
  rw[wH (c (hVE d)),sum_insert f]
  linear_combination wr haA ha1+hz+n+hsum
 have p:=z1 hA hS m' (by rw[k.2,l]) o u (c (hVE d))
 unfold vz at p;rw[if_neg j] at p
 have hpos:1≤ m' u:=by unfold m' vC;simp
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
def vo:List (Int×Int):=
 [(-1,-2),(-1,0),(-1,1),(-1,2),(-1,3),(-1,4),(-1,5),
  (0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,-2),(2,0)]
def vA:List (Int×Int):=
 [(-1,-2),(-1,0),(-1,1),(-1,2),(-1,3),(-1,4),(-1,5),(0,0),(0,1)]
def medD (n:Nat):Nat:=n*(n - 1) / 2
def vk (n uWin:Nat):Nat:=max 2 (n / 2 - uWin)
def vr (n:Nat):Nat:=(n+1) / 2+1
def mN (n:Nat):Nat:=2^n
def v2 (n:Nat) (m j:Int) (t r:Nat):Bool:=
 (m== -1 || m== 0) && (t≤2) && (2≤ r) && (2*r+2 - t≤ n) &&
 !(t== 0 && (j== -2 || r< j.toNat || (m== 0 && j== 1)))
def w1 (n s x y:Nat):Bool:=
 let h:=s - 2
 let l:=n - (s - 1)
 if h== 0 then x== 1 && y== 0
 else 0< x+y && x+y≤ n && (x<2 || x≤ l)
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
def vu (V:MedVars) (t r:Nat):ℚ:=
 if r== 1 then
  (1 / 4:ℚ)*(vo.filter (·.1== (t:Int))).foldl (fun acc c=>acc+V.p c.1 c.2) 0
 else
  vA.foldl (fun acc c=>if v2 V.n c.1 c.2 t r then acc+V.x c.1 c.2 t r else acc) 0
def wd (V:MedVars):ℚ:=V.p (-1) 4 - V.p 1 4+2*V.p 1 3+V.T
def vZ (V:MedVars):ℚ:=V.p (-1) 5+2*V.p 1 4
def wb (V:MedVars):ℚ:=V.p (-1) 3 - V.p 1 3+2*V.p 1 2 - 2*V.T
def vO (n t r i s:Nat):Nat:=
 let h:=s - 2
 let d:=medD n
 let c1:=iComb (2 - (t:Int)) ((i:Int) - (t:Int))
 let c2:=iComb ((n:Int) - 2 - 2*(r:Int)+(t:Int)) ((h:Int) - (r:Int) - (i:Int)+(t:Int))
 d*(2^(2*r))*c1*c2
def vT (n k r:Nat) (mult:Nat):ℚ:=
 let denom:=Nat.choose (n - 2) (k - 1)
 let top:Int:=(n:Int) - 2 - 2*(r:Int)
 let bot:Int:=(k:Int) - 1 - (r:Int)
 if denom== 0 then 0 else ((mult*(2^(2*r))*iComb top bot:Nat):ℚ) / (denom:ℚ)
def w5 (j:Int):ℚ:=
 if j== 1 then 9 / 64 else 1 / (2^(j.toNat+2):ℚ)
def medB:ℚ:=67 / 256
def w4:ℚ:=3 / 512
def v5 (V:MedVars) (tid:Nat) (a1 a2:Int):ℚ:=
 let n:=V.n
 let d:ℚ:=(medD n:ℚ)
 let tN:ℚ:=(mN n:ℚ)
 let sumM2 (m j:Int):ℚ:=
  (16:ℚ)*((if v2 n m j 0 2 then V.x m j 0 2 else 0)+
   (if v2 n m j 1 2 then V.x m j 1 2 else 0)+
   (if v2 n m j 2 2 then V.x m j 2 2 else 0))
 let sumM3 (m j:Int):ℚ:=
  (64:ℚ)*((if v2 n m j 0 3 then V.x m j 0 3 else 0)+
   (if v2 n m j 1 3 then V.x m j 1 3 else 0)+
   (if v2 n m j 2 3 then V.x m j 2 3 else 0))
 let sumF (m j:Int):ℚ:=
  [0,1,2].foldl (fun acc t=>
   (List.range (n / 2+1)).foldl (fun a r=>
    if v2 n m j t r then a+V.x m j t r else a) acc) 0
 let sumFprop (m j:Int):ℚ:=
  (List.range (n / 2+1)).foldl (fun a r=>
   if v2 n m j 0 r then a+V.x m j 0 r else a) 0
 let sumEnd (m j:Int):ℚ:=
  [0,1,2].foldl (fun acc t=>
   (List.range (n / 2+1)).foldl (fun a r=>
    if v2 n m j t r && (t== 2 || r< j.toNat) then a+V.x m j t r else a) acc) 0
 let sumZ (s:Nat) (f:Nat→ Nat→ℚ):ℚ:=
  (zL n s).foldl (fun acc p=>acc+f p.1 p.2*V.Z s p.1 p.2) 0
 let sumV (s:Nat) (f:Nat→ℚ):ℚ:=
  (xV n s).foldl (fun acc x=>acc+f x*V.v s x) 0
 let sumR (i s:Nat):ℚ:=
  [0,1,2].foldl (fun acc t=>
   (List.range (n / 2+1)).foldl (fun a r=>
    if 1≤ r && 2*r+2 - t≤ n then
     a+((vO n t r i s:ℚ) / tN)*vu V t r
    else a) acc) 0
 let sumE (k:Nat) (useR:Bool):ℚ:=
  (List.range (n / 2+1)).foldl (fun a r=>
   if 1≤ r && 2*r+2≤ n then
    a+vT n k r (if useR then r else 1)*vu V 0 r
   else a) 0
 match tid with
 | 0=>(10:ℚ) / tN*V.H - sumZ 5 (fun x y=>if 3≤ x && 1≤ y then 1 else 0)
 | 1=>(4:ℚ) / tN*V.H - sumZ 5 (fun x _ => if 4≤ x then 1 else 0)
 | 2=>(8:ℚ) / tN*V.H - sumZ 6 (fun x _ => if 4≤ x then 1 else 0)
 | 3=>(36:ℚ) / tN*V.H - (10*d) / tN*V.p 1 4 - sumZ 6 (fun x _ => if 4≤ x then 1 else 0)
 | 4=>(21*d) / tN*V.T - sumZ 4 (fun x _ => if 3≤ x then 1 else 0)
 | 5=>(d / 5)*wd V+(d / 6)*vZ V - ((n / 5:Nat):ℚ)
 | 6=>wd V - ((5*(n / 5):Nat):ℚ) / d
 | 7=>vZ V - ((6*(n / 6):Nat):ℚ) / d
 | 8=>V.p (-1) 3+V.p 1 3+V.p (-1) 4+V.p 1 4+V.p (-1) 5+
  (1 / 3:ℚ)*(V.p (-1) 2+V.p 1 2) - (n:ℚ) / d
 | 9=>((12 - n:Nat):ℚ)*V.H - d*V.p 1 4
 | 10=>(8:ℚ)*V.H+d*wb V - 8
 | 11=>d*V.p (-1) 2+27*V.H - 30
 | 12=>((n / 5:Nat):ℚ)*V.H+(d / 5)*wd V - ((n / 5:Nat):ℚ)
 | 13=>V.H - 1
 | 14=>3*(V.p (-1) 4 - V.p 1 4) - 2*V.T+V.p 1 3
 | 15=>V.H
 | 16=>vo.foldl (fun acc c=>acc+V.p c.1 c.2) 0 - 1
 | 17=>vo.foldl (fun acc c=>acc+(c.2.natAbs:ℚ)*V.p c.1 c.2) 0 - 2*(V.p 0 0+V.p 0 1)
 | 18=>d*(V.p 2 (-2)+V.p 2 0) - 1
 | 19=>
  let eta:Int:=if a1== 0 then 1 else 0
  [0,1,2].foldl (fun acc t=>
   (List.range (n / 2+1)).foldl (fun a r=>
    if v2 n a1 a2 t r then
     let top:=2*(r:Int) - (t:Int) - 2*eta
     let bot:=(r:Int) - eta - (if t== 2 then 1 else 0)
     a+((2^(2*r):Nat):ℚ) / (iComb top bot:ℚ)*V.x a1 a2 t r
    else a) acc) 0 - V.p a1 a2
 | 20=>sumF 0 a1 - (1 / 12 - medB / 4)*sumM2 0 a1 - (medB / 4)*V.p 0 a1
 | 21=>sumF 0 a1+(w4 / 4)*sumM3 0 a1 - (1 / 12 - medB / 4)*sumM2 0 a1 - ((medB+w4) / 4)*V.p 0 a1
 | 22=>sumM2 0 a1 - V.p 0 a1
 | 23=>sumM3 0 a1+2*sumM2 0 a1 - ((3 - a1:Int):ℚ)*V.p 0 a1
 | 24=>sumF (-1) a1 - medB*V.p (-1) a1
 | 25=>sumF (-1) a1+w4*sumM2 (-1) a1 - (medB+w4)*V.p (-1) a1
 | 26=>sumM2 (-1) a1 - 3*V.p (-1) a1
 | 27=>sumFprop (-1) a1 - w5 a1*V.p (-1) a1
 | 28=>
  (List.range (n / 2+1)).foldl (fun a r=>
   if v2 n (-1) a1 0 r then
    a+((2^(2*r):Nat):ℚ) / (iComb (2*(r:Int) - a1) (r:Int):ℚ)*V.x (-1) a1 0 r
   else a) 0 - V.p (-1) a1
 | 29=>sumF (-1) a1 - (9 / 64+w5 a1)*V.p (-1) a1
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
 | 47=>-V.H+(d / 6)*vZ V
 | 48=>V.H - (V.hFix:ℚ)
 | _ => 0
def vd (tid:Nat):Bool:=
 tid== 16 || tid== 17 || tid== 38 || tid== 39 || tid== 40 || tid== 41 || tid== 42 ||
 tid== 44 || tid== 47 || tid== 48
def vw (n hFix uWin:Nat) (r:Nat×Int×Int×Int):Bool:=
 let (tid,a1,a2,y):=r
 let aLo:=vk n uWin
 let bHi:=vr n
 let signOk:=vd tid || 0≤ y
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
  | 19=>(a1== -1 || a1== 0) && vA.contains (a1,a2)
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
 (∀ s,vk V.n V.uWin< s→ s≤ vr V.n→∀ x∈xV V.n s,
  (V.n:ℚ)*V.v s x≤
   (zL V.n s).foldl (fun acc p=>
    if p.1== x then
     acc+((V.n - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0):Nat):ℚ)*V.Z s p.1 p.2
    else acc) 0)∧
 (∀ tid a1 a2,vw V.n V.hFix V.uWin (tid,a1,a2,0)=true→
  if vd tid then v5 V tid a1 a2=0 else v5 V tid a1 a2≤0)
def ve (f2 f1 f0 y:Int):Int:=(f2*y+f1)*y+f0
def vD (f2 f1 f0 lo hi:Int):Int:=
 if lo >hi then 0
 else
  let b0:=min (ve f2 f1 f0 lo) (ve f2 f1 f0 hi)
  if f2 >0 then
   let q:=(-f1).ediv (2*f2)
   let b1:=if lo≤ q && q≤ hi then min b0 (ve f2 f1 f0 q) else b0
   if lo≤ q+1 && q+1≤ hi then min b1 (ve f2 f1 f0 (q+1)) else b1
  else b0
omit hss_m in
lemma wG (f2 f1 f0 lo hi y:Int) (hlo:lo≤ y) (hhi:y≤ hi) :
 vD f2 f1 f0 lo hi≤ ve f2 f1 f0 y:=by
 unfold vD
 have c:¬ (lo >hi):=by omega
 simp only[c,itf];by_cases p:f2 >0
 · simp only[p,itt]
   set q:=(-f1).ediv (2*f2)
   have d:(0:Int)<2*f2:=by omega
   have hmod_lo:0≤(-f1).emod (2*f2):=Int.emod_nonneg (-f1) (by omega)
   have hmod_hi:(-f1).emod (2*f2)<2*f2:=Int.emod_lt_of_pos (-f1) d;have hdiv_eq:2*f2*q+(-f1).emod (2*f2)=-f1:=Int.mul_ediv_add_emod (-f1) (2*f2)
   have hq_lo:2*f2*q≤-f1:=by omega
   have hq_hi:-f1<2*f2*(q+1):=by nlinarith
   have e:∀ a b:Int,
    ve f2 f1 f0 a≤ ve f2 f1 f0 b↔(b - a)*(f2*(a+b)+f1)≥0:=fun a b=>by
    unfold ve;constructor <;> intro h <;> nlinarith
   have hmin_ge:∀ m:Int,
    (y=lo→ m≤ ve f2 f1 f0 lo)→
    (y=hi→ m≤ ve f2 f1 f0 hi)→
    (lo≤ q∧q≤ hi→ m≤ ve f2 f1 f0 q)→
    (lo≤ q+1∧q+1≤ hi→ m≤ ve f2 f1 f0 (q+1))→
    (if lo≤ q+1∧q+1≤ hi then
     min (if lo≤ q∧q≤ hi then min (min (ve f2 f1 f0 lo) (ve f2 f1 f0 hi)) (ve f2 f1 f0 q)
      else min (ve f2 f1 f0 lo) (ve f2 f1 f0 hi))
      (ve f2 f1 f0 (q+1))
     else if lo≤ q∧q≤ hi then min (min (ve f2 f1 f0 lo) (ve f2 f1 f0 hi)) (ve f2 f1 f0 q)
      else min (ve f2 f1 f0 lo) (ve f2 f1 f0 hi))≤ m→
    True:=fun _ _ _ _ _ _ => trivial
   set bestVal:Int:=if lo≤ q+1 && q+1≤ hi then
    min (if lo≤ q && q≤ hi then min (min (ve f2 f1 f0 lo) (ve f2 f1 f0 hi)) (ve f2 f1 f0 q)
     else min (ve f2 f1 f0 lo) (ve f2 f1 f0 hi))
     (ve f2 f1 f0 (q+1))
    else if lo≤ q && q≤ hi then min (min (ve f2 f1 f0 lo) (ve f2 f1 f0 hi)) (ve f2 f1 f0 q)
     else min (ve f2 f1 f0 lo) (ve f2 f1 f0 hi)
   have f:bestVal≤ ve f2 f1 f0 y:=by
    have g:bestVal≤ ve f2 f1 f0 lo:=by
     dsimp only[bestVal];split_ifs <;> simp only[min_le_iff,le_refl,true_or]
    have j:bestVal≤ ve f2 f1 f0 hi:=by
     dsimp only[bestVal];split_ifs <;> simp only[min_le_iff,le_refl,true_or,or_true]
    have k:lo≤ q→ q≤ hi→ bestVal≤ ve f2 f1 f0 q:=fun h1 h2=>by
     have hb:(lo≤ q && q≤ hi)=true:=by simp[h1,h2]
     dsimp only[bestVal];simp only[hb,itt];split_ifs <;> simp only[min_le_iff,le_refl,true_or,or_true]
    have l:lo≤ q+1→ q+1≤ hi→ bestVal≤ ve f2 f1 f0 (q+1):=fun h1 h2=>by
     have hb:(lo≤ q+1 && q+1≤ hi)=true:=by simp[h1,h2]
     dsimp only[bestVal];simp only[hb,itt,min_le_right]
    by_cases hyl:y≤ q
    · by_cases r:q≤ hi
      · exact (k (by omega) r).trans ((e q y).mpr (mul_nonneg_of_nonpos_of_nonpos (by omega) (by nlinarith)))
      · exact j.trans ((e hi y).mpr (mul_nonneg_of_nonpos_of_nonpos (by omega) (by nlinarith)))
    · have hyr:q+1≤ y:=by omega
      by_cases s:lo≤ q+1
      · exact (l s (by omega)).trans ((e (q+1) y).mpr (mul_nonneg (by omega) (by nlinarith)))
      · exact g.trans ((e lo y).mpr (mul_nonneg (by omega) (by nlinarith)))
   convert f using 2
 · simp only[p,itf]
   by_cases t:y=lo
   · subst t;exact min_le_left _ _
   · by_cases u:y=hi
     · subst u;exact min_le_right _ _
     · have hpos1:(0:Int)< y - lo:=by omega
       have hpos2:(0:Int)< hi - y:=by omega
       have hconc:(hi - lo)*ve f2 f1 f0 y≥
        (hi - y)*ve f2 f1 f0 lo+(y - lo)*ve f2 f1 f0 hi:=by
        unfold ve;have hid:(hi - lo)*((f2*y+f1)*y+f0) -
         ((hi - y)*((f2*lo+f1)*lo+f0)+(y - lo)*((f2*hi+f1)*hi+f0))=
         (-f2)*(hi - lo)*(y - lo)*(hi - y):=by ring
        have n:0≤(-f2)*(hi - lo):=mul_nonneg (by omega) (by omega)
        have o:0≤(y - lo)*(hi - y):=mul_nonneg (by omega) (by omega)
        have hprod:0≤(-f2)*(hi - lo)*(y - lo)*(hi - y):=by
         rw[mul_assoc ((-f2)*(hi - lo))];exact mul_nonneg n o
        linarith
       have hm:=min_le_left (ve f2 f1 f0 lo) (ve f2 f1 f0 hi);have hm2:=min_le_right (ve f2 f1 f0 lo) (ve f2 f1 f0 hi);nlinarith
def vS (rows:List (Nat×Int×Int×Int)) (s:Nat) :
 Int×Int×Int×Int×Int×Int×Int×Int×Int:=
 rows.foldl (fun (a0,a1,a2,bx,by_,cz,p40,p31,p03) (tid,a1r,_,y)=>
  let sn:=a1r.toNat
  if tid== 38 && sn== s then (a0+y,a1,a2,bx,by_,cz,p40,p31,p03)
  else if tid== 39 && sn== s then (a0,a1+y,a2,bx,by_,cz,p40,p31,p03)
  else if tid== 40 && sn== s then (a0,a1,a2+y,bx,by_,cz,p40,p31,p03)
  else if tid== 41 && sn== s then (a0,a1,a2,bx+y,by_,cz,p40,p31,p03)
  else if tid== 42 && sn== s then (a0,a1,a2,bx,by_+y,cz,p40,p31,p03)
  else if tid== 37 && sn== s then (a0,a1,a2,bx,by_,cz+y,p40,p31,p03)
  else if (tid== 1 && s== 5) || (tid== 2 && s== 6) || (tid== 3 && s== 6) then
   (a0,a1,a2,bx,by_,cz,p40 - y,p31,p03)
  else if tid== 0 && s== 5 then (a0,a1,a2,bx,by_,cz,p40,p31 - y,p03)
  else if tid== 4 && s== 4 then (a0,a1,a2,bx,by_,cz,p40,p31,p03 - y)
  else (a0,a1,a2,bx,by_,cz,p40,p31,p03)) (0,0,0,0,0,0,0,0,0)
def vB (rows:List (Nat×Int×Int×Int)) (n s x:Nat):Int:=
 rows.foldl (fun acc (tid,a1r,_,y)=>
  if tid== 43 && a1r.toNat== s then acc+y
  else if tid== 44 && a1r.toNat== s then acc - (n*x:Nat)*y
  else acc) 0
def vg (rows:List (Nat×Int×Int×Int)) (n s x:Nat):Int:=
 let c:=vB rows n s x
 if c<0 then -c else 0
def vt (rows:List (Nat×Int×Int×Int)) (n aLo s:Nat):Int:=
 let h:=s - 2
 let l:=n - (s - 1)
 let (a0,a1,a2,bx,by_,cz,p40,p31,p30):=vS rows s
 let hasV:=aLo< s
 let nI:Int:=n
 let hI:Int:=h
 if h== 0 then
  let v1:=if hasV then vg rows n s 1 else 0
  let val:=2*nI*(bx+cz) - 2*v1*(nI - hI - 1)
  min 0 val
 else
  if !hasV && p40== 0 && p31== 0 && p30== 0 &&
   a0≥0 && a2≥0 && a0*a2≥ a1*a1 && 2*bx≥ a0 && 2*by_≥ a2 && cz≥0 then 0
  else
   (List.range (l+1)).foldl (fun best (x:Nat)=>
    let xI:Int:=x
    let ylo:Int:=if x== 0 then 1 else 0
    let yhi:Int:=nI - xI
    if ylo >yhi then best
    else
     let vfy:=if hasV && x≥1 then vg rows n s x else 0
     let f2:=nI*a2
     let f1:=nI*(2*a1*xI+2*by_ - a2)
     let f0:=nI*(a0*xI*(xI - 1)+2*bx*xI+2*cz)
     let penAt (lo:Int):Int:=
      let cp:=(if (s== 5 || s== 6) && x≥4 then 2*nI*p40 else 0)+
       (if s== 5 && x≥3 && lo≥1 then 2*nI*p31 else 0)+
       (if s== 4 && x≥3 then 2*nI*p30 else 0)
      let vp:=if x≥1 && vfy >0 then
       -2*vfy*(nI - hI - xI - (if xI+lo≥2 then 1 else 0))
       else 0
      cp+vp
     let needSplit:=((s== 5 && x≥3 && p31 != 0) || (x== 1 && vfy >0)) && ylo<1 && 1≤ yhi
     let cur:=
      if needSplit then
       min (vD f2 f1 (f0+penAt ylo) ylo 0)
        (vD f2 f1 (f0+penAt 1) 1 yhi)
      else
       vD f2 f1 (f0+penAt ylo) ylo yhi
     min best cur) 0
def wk (rows:List (Nat×Int×Int×Int)) (n aLo s x y:Nat):Int:=
 let (a0,a1,a2,bx,by_,cz,p40,p31,p30):=vS rows s
 let nI:Int:=n;let hI:Int:=((s - 2:Nat):Int);let xI:Int:=x;let yI:Int:=y
 let base:=2*nI*(a0*((x*(x - 1) / 2:Nat):Int)+a1*(xI*yI)+
  a2*((y*(y - 1) / 2:Nat):Int)+bx*xI+by_*yI+cz)
 let cp:=(if (s== 5 || s== 6) && x≥4 then 2*nI*p40 else 0)+
  (if s== 5 && x≥3 && y≥1 then 2*nI*p31 else 0)+
  (if s== 4 && x≥3 then 2*nI*p30 else 0)
 let vp:=if aLo< s && x≥1 then
  -2*(vg rows n s x)*(nI - hI - xI - (if 2≤ x+y then 1 else 0))
  else 0
 base+cp+vp
omit hss_m in
lemma wO (rows:List (Nat×Int×Int×Int)) (n aLo s x y:Nat)
 (hsn:s≤ n) (hv:w1 n s x y=true) :
 vt rows n aLo s≤ wk rows n aLo s x y∧vt rows n aLo s≤0:=by
 have c:∀ (L:List Nat) (init:Int) (g:Nat→ Int),
  L.foldl (fun b a=>min b (g a)) init≤ init∧
  (∀ a∈L,L.foldl (fun b a' =>min b (g a')) init≤ g a):=by
  intro L init g;induction L generalizing init with
  | nil=>exact ⟨le_rfl,fun _ h=>by simp at h⟩
  | cons hd tl ih=>
   simp only[lfc];have h1:=ih (min init (g hd));refine ⟨h1.1.trans (min_le_left _ _),fun a ha=>?_⟩;rcases List.mem_cons.mp ha with rfl | htl
   · exact h1.1.trans (min_le_right _ _)
   · exact h1.2 a htl
 unfold vt wk;dsimp only
 set p:=vS rows s
 rcases p with ⟨a0,a1,a2,bx,by_,cz,p40,p31,p30⟩;dsimp only;unfold w1 at hv;dsimp only at hv;by_cases hu:s - 2== 0
 · simp only[hu,itt] at hv ⊢
   simp only[qba,beq_iff_eq] at hv;rcases hv with ⟨rfl,rfl⟩;refine ⟨?_,min_le_left _ _⟩
   have d:s - 2=0:=beq_iff_eq.mp (by simpa using hu)
   simp only[Nat.cast_one,Nat.sub_self,Nat.cast_zero,mul_zero,az0,za0,
    show ¬(2≤1+0) by decide,itf,sub_zero,d,le_refl,and_self]
   by_cases h:aLo< s
   · simp only[h,true_and,ge_iff_le,le_refl,itt,min_le_iff,
      show ¬(4≤1) by decide,show ¬(3≤1) by decide,decide_false,decide_true,
      Bool.and_false,Bool.false_and,bat,bft,itf,az0]
     exact oR (le_of_eq (by ring))
   · simp only[h,false_and,itf,min_le_iff,az0,
      show ¬(4≤1) by decide,show ¬(3≤1) by decide,decide_false,
      Bool.and_false,Bool.false_and,bft,Nat.zero_div,Nat.cast_zero,mul_zero,mul_one]
     exact oR (le_of_eq (by ring))
 · rw[if_neg hu] at hv ⊢;simp only[qba,qbot,dq] at hv
   have hx_le:x≤ n - (s - 1):=by
    rcases hv.2 with hx2 | hxl
    · omega
    · exact hxl
   have hxy_le:x+y≤ n:=hv.1.2;have hxy_pos:0< x+y:=hv.1.1
   have e:∀ k:Nat,2*((k*(k - 1) / 2:Nat):Int)=(k:Int)*((k:Int) - 1):=fun k=>by
    have f:2∣k*(k - 1):=Nat.even_mul_pred_self k |>.two_dvd;have j:2*(k*(k - 1) / 2)=k*(k - 1):=Nat.mul_div_cancel' f;cases k with
    | zero=>simp
    | succ k' =>
     have:(2*((k' +1)*k' / 2):Nat)=(k' +1)*k':=by simpa using j
     have hq:2*(((k' +1)*k' / 2:Nat):Int)=((k' +1:Nat):Int)*(k':Int):=by exact_mod_cast this
     rw[nca,Nat.cast_one] at hq ⊢;simpa only[Nat.add_sub_cancel,add_sub_cancel_right] using hq
   have l:∀ f0_pen:Int,
    ve ((n:Int)*a2) ((n:Int)*(2*a1*(x:Int)+2*by_ - a2))
     ((n:Int)*(a0*(x:Int)*((x:Int) - 1)+2*bx*(x:Int)+2*cz)+f0_pen) (y:Int)=
    2*(n:Int)*(a0*((x*(x - 1) / 2:Nat):Int)+a1*((x:Int)*(y:Int))+
     a2*((y*(y - 1) / 2:Nat):Int)+bx*(x:Int)+by_*(y:Int)+cz)+f0_pen:=fun f0_pen=>by
    unfold ve;have m:=e x;have o:=e y
    linear_combination -(n:Int)*a0*m - (n:Int)*a2*o
   by_cases hw:(!decide (aLo< s) && p40== 0 && p31== 0 && p30== 0 &&
    decide (a0≥0) && decide (a2≥0) && decide (a0*a2≥ a1*a1) &&
    decide (2*bx≥ a0) && decide (2*by_≥ a2) && decide (cz≥0))=true
   · simp only[hw,itt]
     simp only[qba,Bool.not_eq_true',beq_iff_eq,dq,decide_eq_false_iff_not] at hw;rcases hw with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnoV,hp40⟩,hp31⟩,hp30⟩,ha0⟩,ha2⟩,hdet⟩,hbx⟩,hby⟩,hcz⟩;refine ⟨?_,le_rfl⟩;rw[hp40,hp31,hp30];simp only[hnoV,false_and,itf,mul_zero,az0,ite_self];have q:0≤ a0*((x*(x - 1) / 2:Nat):Int)+a1*((x:Int)*(y:Int))+
      a2*((y*(y - 1) / 2:Nat):Int)+bx*(x:Int)+by_*(y:Int)+cz:=by
      have m:=e x;have o:=e y
      have h2nn:0≤ a0*(x:Int)^2+2*a1*(x:Int)*(y:Int)+a2*(y:Int)^2:=by
       by_cases hx:a0=0
       · have r:a1=0:=by nlinarith
         rw[hx,r];nlinarith [sq_nonneg (y:Int)]
       · have ha0pos:0< a0:=by omega
         have hsq:0≤(a0*(x:Int)+a1*(y:Int))^2+(a0*a2 - a1*a1)*(y:Int)^2:=by
          nlinarith [sq_nonneg (a0*(x:Int)+a1*(y:Int)),sq_nonneg (y:Int)]
         have hid:(a0*(x:Int)+a1*(y:Int))^2+(a0*a2 - a1*a1)*(y:Int)^2=
          a0*(a0*(x:Int)^2+2*a1*(x:Int)*(y:Int)+a2*(y:Int)^2):=by ring
         nlinarith
      nlinarith
     simp only[decide_false,Bool.false_and,bft,itf,az0]
     exact mul_nonneg (by positivity) q
   · simp only[hw,itf]
     have hfl:=c (List.range (n - (s - 1)+1)) 0 (fun (x':Nat)=>
      let xI:Int:=x'
      let ylo:Int:=if x' == 0 then 1 else 0
      let yhi:Int:=(n:Int) - xI
      if ylo >yhi then 0
      else
       let vfy:=if aLo< s && x' ≥1 then vg rows n s x' else 0
       let f2:=(n:Int)*a2
       let f1:=(n:Int)*(2*a1*xI+2*by_ - a2)
       let f0:=(n:Int)*(a0*xI*(xI - 1)+2*bx*xI+2*cz)
       let penAt (lo:Int):Int:=
        (if (s== 5 || s== 6) && x' ≥4 then 2*(n:Int)*p40 else 0)+
        (if s== 5 && x' ≥3 && lo≥1 then 2*(n:Int)*p31 else 0)+
        (if s== 4 && x' ≥3 then 2*(n:Int)*p30 else 0)+
        (if x' ≥1 && vfy >0 then -2*vfy*((n:Int) - (s - 2:Nat) - xI - (if xI+lo≥2 then 1 else 0)) else 0)
       let needSplit:=((s== 5 && x' ≥3 && p31 != 0) || (x' == 1 && vfy >0)) && ylo<1 && 1≤ yhi
       let cur:=if needSplit then min (vD f2 f1 (f0+penAt ylo) ylo 0) (vD f2 f1 (f0+penAt 1) 1 yhi)
        else vD f2 f1 (f0+penAt ylo) ylo yhi
       cur)
     have t:∀ (L:List Nat) (init:Int) (p':Nat→ Bool) (g:Nat→ Int),
      init≤0→
      L.foldl (fun b a=>if p' a then b else min b (g a)) init≤ init∧
      (∀ a∈L,p' a=false→ L.foldl (fun b a' =>if p' a' then b else min b (g a')) init≤ g a):=by
      intro L init p' g hinit;induction L generalizing init with
      | nil=>exact ⟨le_rfl,fun _ h=>by simp at h⟩
      | cons hd tl ih=>
       simp only[lfc];by_cases hp:p' hd=true
       · simp only[hp,itt];have h1:=ih init hinit
         exact ⟨h1.1,fun a ha hpa=>by
          rcases List.mem_cons.mp ha with rfl | htl
          · rw[hp] at hpa;exact absurd hpa (by decide)
          · exact h1.2 a htl hpa⟩
       · have u:p' hd=false:=Bool.eq_false_iff.mpr hp;simp only[u,itf];have h1:=ih (min init (g hd)) ((min_le_left _ _).trans hinit)
         exact ⟨h1.1.trans (min_le_left _ _),fun a ha hpa=>by
          rcases List.mem_cons.mp ha with rfl | htl
          · exact h1.1.trans (min_le_right _ _)
          · exact h1.2 a htl hpa⟩
     have v:=t (List.range (n - (s - 1)+1)) 0
      (fun x' =>decide ((if x' == 0 then (1:Int) else 0)>(n:Int) - (x':Int)))
      (fun (x':Nat)=>
       let xI:Int:=x'
       let ylo:Int:=if x' == 0 then 1 else 0
       let yhi:Int:=(n:Int) - xI
       let vfy:=if aLo< s && x' ≥1 then vg rows n s x' else 0
       let f2:=(n:Int)*a2
       let f1:=(n:Int)*(2*a1*xI+2*by_ - a2)
       let f0:=(n:Int)*(a0*xI*(xI - 1)+2*bx*xI+2*cz)
       let penAt (lo:Int):Int:=
        (if (s== 5 || s== 6) && x' ≥4 then 2*(n:Int)*p40 else 0)+
        (if s== 5 && x' ≥3 && lo≥1 then 2*(n:Int)*p31 else 0)+
        (if s== 4 && x' ≥3 then 2*(n:Int)*p30 else 0)+
        (if x' ≥1 && vfy >0 then -2*vfy*((n:Int) - (s - 2:Nat) - xI - (if xI+lo≥2 then 1 else 0)) else 0)
       let needSplit:=((s== 5 && x' ≥3 && p31 != 0) || (x' == 1 && vfy >0)) && ylo<1 && 1≤ yhi
       if needSplit then min (vD f2 f1 (f0+penAt ylo) ylo 0) (vD f2 f1 (f0+penAt 1) 1 yhi)
       else vD f2 f1 (f0+penAt ylo) ylo yhi) le_rfl
     have w:(List.range (n - (s - 1)+1)).foldl (fun best (x':Nat)=>
      if (if x' == 0 then (1:Int) else 0)>(n:Int) - (x':Int) then best
      else min best (
       let xI:Int:=x'
       let ylo:Int:=if x' == 0 then 1 else 0
       let yhi:Int:=(n:Int) - xI
       let vfy:=if aLo< s && x' ≥1 then vg rows n s x' else 0
       let f2:=(n:Int)*a2
       let f1:=(n:Int)*(2*a1*xI+2*by_ - a2)
       let f0:=(n:Int)*(a0*xI*(xI - 1)+2*bx*xI+2*cz)
       let penAt (lo:Int):Int:=
        (if (s== 5 || s== 6) && x' ≥4 then 2*(n:Int)*p40 else 0)+
        (if s== 5 && x' ≥3 && lo≥1 then 2*(n:Int)*p31 else 0)+
        (if s== 4 && x' ≥3 then 2*(n:Int)*p30 else 0)+
        (if x' ≥1 && vfy >0 then -2*vfy*((n:Int) - (s - 2:Nat) - xI - (if xI+lo≥2 then 1 else 0)) else 0)
       let needSplit:=((s== 5 && x' ≥3 && p31 != 0) || (x' == 1 && vfy >0)) && ylo<1 && 1≤ yhi
       if needSplit then min (vD f2 f1 (f0+penAt ylo) ylo 0) (vD f2 f1 (f0+penAt 1) 1 yhi)
       else vD f2 f1 (f0+penAt ylo) ylo yhi)) 0=
      (List.range (n - (s - 1)+1)).foldl (fun b (a:Nat)=>
       if decide ((if a== 0 then (1:Int) else 0)>(n:Int) - (a:Int)) then b
       else min b (
        let xI:Int:=a
        let ylo:Int:=if a== 0 then 1 else 0
        let yhi:Int:=(n:Int) - xI
        let vfy:=if aLo< s && a≥1 then vg rows n s a else 0
        let f2:=(n:Int)*a2
        let f1:=(n:Int)*(2*a1*xI+2*by_ - a2)
        let f0:=(n:Int)*(a0*xI*(xI - 1)+2*bx*xI+2*cz)
        let penAt (lo:Int):Int:=
         (if (s== 5 || s== 6) && a≥4 then 2*(n:Int)*p40 else 0)+
         (if s== 5 && a≥3 && lo≥1 then 2*(n:Int)*p31 else 0)+
         (if s== 4 && a≥3 then 2*(n:Int)*p30 else 0)+
         (if a≥1 && vfy >0 then -2*vfy*((n:Int) - (s - 2:Nat) - xI - (if xI+lo≥2 then 1 else 0)) else 0)
        let needSplit:=((s== 5 && a≥3 && p31 != 0) || (a== 1 && vfy >0)) && ylo<1 && 1≤ yhi
        if needSplit then min (vD f2 f1 (f0+penAt ylo) ylo 0) (vD f2 f1 (f0+penAt 1) 1 yhi)
        else vD f2 f1 (f0+penAt ylo) ylo yhi)) 0:=by
      refine congrArg (fun fn=>(List.range (n - (s - 1)+1)).foldl fn 0) (funext fun b=>funext fun a=>by
       by_cases h:(if a== 0 then (1:Int) else 0)>(n:Int) - (a:Int)
       · simp only[h,itt,decide_true]
       · simp only[h,itf,decide_false,bft])
     have z:x∈List.range (n - (s - 1)+1):=List.mem_range.mpr (by omega)
     have hb:(if x== 0 then (1:Int) else 0)≤(y:Int):=by
      by_cases hy:x=0 <;> simp[hy] <;> omega
     have hc:(y:Int)≤(n:Int) - (x:Int):=by omega
     have u:decide ((if x== 0 then (1:Int) else 0)>(n:Int) - (x:Int))=false:=by
      simp only[decide_eq_false_iff_not];omega
     rw[w];refine ⟨?_,v.1⟩;have he:=v.2 x z u;refine he.trans ?_;dsimp only
     have hvfy_nn:0≤ vg rows n s x:=by
      unfold vg;dsimp only;split_ifs <;> omega
     have hpen_eq:∀ lo:Int,
      ((s== 5 && x≥3 && p31 != 0)=false→(if s== 5 && x≥3 && lo≥1 then 2*(n:Int)*p31 else 0)=
       (if s== 5 && x≥3 && y≥1 then 2*(n:Int)*p31 else 0))→
      ((x== 1 && (if aLo< s && x≥1 then vg rows n s x else 0)>0)=false→
       (if x≥1 && (if aLo< s && x≥1 then vg rows n s x else 0)>0 then
        -2*(if aLo< s && x≥1 then vg rows n s x else 0)*((n:Int) - (s - 2:Nat) - (x:Int) - (if (x:Int)+lo≥2 then 1 else 0))
       else 0)=
       (if aLo< s && x≥1 then
        -2*vg rows n s x*((n:Int) - (s - 2:Nat) - (x:Int) - (if 2≤ x+y then 1 else 0))
       else 0))→ True:=fun _ _ _ => trivial
     have hf :
      (if x≥1 && (if aLo< s && x≥1 then vg rows n s x else 0)>0 then
       -2*(if aLo< s && x≥1 then vg rows n s x else 0)*((n:Int) - (s - 2:Nat) - (x:Int) - (if (x:Int)+(y:Int)≥2 then 1 else 0))
      else 0)=
      (if aLo< s && x≥1 then
       -2*vg rows n s x*((n:Int) - (s - 2:Nat) - (x:Int) - (if 2≤ x+y then 1 else 0))
      else 0):=by
      by_cases hz:aLo< s∧1≤ x
      · simp only[hz.1,hz.2,decide_true,bat,itt]
        by_cases hvp:vg rows n s x >0
        · simp only[hvp,decide_true,bat,itt];split_ifs <;> omega
        · have hv0:vg rows n s x=0:=by omega
          simp[hvp,hv0]
      · have hi:¬ (aLo< s∧x≥1):=hz;simp[hi]
     let penF (lo:Int):Int:=
      (if (s== 5 || s== 6) && x≥4 then 2*(n:Int)*p40 else 0)+
      (if s== 5 && x≥3 && lo≥1 then 2*(n:Int)*p31 else 0)+
      (if s== 4 && x≥3 then 2*(n:Int)*p30 else 0)+
      (if x≥1 && (if aLo< s && x≥1 then vg rows n s x else 0)>0 then
       -2*(if aLo< s && x≥1 then vg rows n s x else 0)*((n:Int) - (s - 2:Nat) - (x:Int) - (if (x:Int)+lo≥2 then 1 else 0))
      else 0)
     by_cases hsp:(((s== 5 && x≥3 && p31 != 0) || (x== 1 && (if aLo< s && x≥1 then vg rows n s x else 0)>0)) &&
      (if x== 0 then (1:Int) else 0)<1 && 1≤(n:Int) - (x:Int))=true
     · simp only[hsp,itt]
       by_cases hy0:y=0
       · subst hy0;refine (min_le_left _ _).trans ?_;have hq:=wG ((n:Int)*a2) ((n:Int)*(2*a1*(x:Int)+2*by_ - a2))
          ((n:Int)*(a0*(x:Int)*((x:Int) - 1)+2*bx*(x:Int)+2*cz)+penF (if x== 0 then 1 else 0))
          (if x== 0 then 1 else 0) 0 0 hb le_rfl
         rw[show (0:Int)=((0:Nat):Int) from rfl,l] at hq
         have hj:x≠0:=by omega
         simp only[hj,beq_iff_eq,itf] at hq ⊢;refine le_trans hq (le_of_eq ?_);dsimp only[penF];rw[← hf];simp;ring
       · refine (min_le_right _ _).trans ?_;have hq:=wG ((n:Int)*a2) ((n:Int)*(2*a1*(x:Int)+2*by_ - a2))
          ((n:Int)*(a0*(x:Int)*((x:Int) - 1)+2*bx*(x:Int)+2*cz)+penF 1)
          1 ((n:Int) - (x:Int)) (y:Int) (by omega) hc
         rw[l] at hq;refine le_trans hq (le_of_eq ?_);dsimp only[penF];rw[← hf]
         have hk:1≤ y:=by omega
         by_cases hx1:1≤ x
         · simp only[show (x:Int)+1≥2 by omega,show (x:Int)+(y:Int)≥2 by omega,
            show (1:Int)≥1 from le_rfl,show (y:Int)≥1 by omega,hk,decide_true,bat,itt];ring
         · simp only[show ¬(x≥1) from hx1,show ¬(3≤ x) by omega,show ¬(4≤ x) by omega,
            decide_false,Bool.false_and,Bool.and_false,bft,itf,hk];ring
     · simp only[hsp,itf];have hq:=wG ((n:Int)*a2) ((n:Int)*(2*a1*(x:Int)+2*by_ - a2))
        ((n:Int)*(a0*(x:Int)*((x:Int) - 1)+2*bx*(x:Int)+2*cz)+penF (if x== 0 then 1 else 0))
        (if x== 0 then 1 else 0) ((n:Int) - (x:Int)) (y:Int) hb hc
       rw[l] at hq;refine le_trans hq (le_of_eq ?_);dsimp only[penF];rw[← hf]
       have hx0_y:x=0→1≤ y:=fun hy=>by omega
       have hl:((s== 5 && x≥3 && p31 != 0)=true∨(x== 1 && (if aLo< s && x≥1 then vg rows n s x else 0)>0)=true)→
        (if x== 0 then (1:Int) else 0)<1→1≤(n:Int) - (x:Int)→ False:=by
        intro h1 h2 h3;apply hsp;rw[qba,qba,qbot]
        exact ⟨⟨by rcases h1 with h1 | h1;exact oL h1;exact oR (by simpa using h1),decide_eq_true h2⟩,decide_eq_true h3⟩
       have hm:(if s== 5 && x≥3 && (if x== 0 then (1:Int) else 0)≥1 then 2*(n:Int)*p31 else 0)=
        (if s== 5 && x≥3 && y≥1 then 2*(n:Int)*p31 else 0):=by
        by_cases h5:s=5∧3≤ x∧p31≠0
        · exfalso;apply hl (oL (by simp[h5])) (by simp[show x≠0 by omega]) (by omega)
        · by_cases hp0:p31=0
          · simp[hp0]
          · simp[show ¬(s=5∧3≤ x) from fun ⟨a,b⟩=>h5 ⟨a,b,hp0⟩]
       have hs3:3≤ s:=by have:s - 2≠0:=fun h=>hu (beq_iff_eq.mpr h);omega
       have hn:(if x≥1 && (if aLo< s && x≥1 then vg rows n s x else 0)>0 then
        -2*(if aLo< s && x≥1 then vg rows n s x else 0)*((n:Int) - (s - 2:Nat) - (x:Int) - (if (x:Int)+(if x== 0 then (1:Int) else 0)≥2 then 1 else 0))
        else 0)=
        (if x≥1 && (if aLo< s && x≥1 then vg rows n s x else 0)>0 then
         -2*(if aLo< s && x≥1 then vg rows n s x else 0)*((n:Int) - (s - 2:Nat) - (x:Int) - (if (x:Int)+(y:Int)≥2 then 1 else 0))
        else 0):=by
        by_cases hx1:x=1∧(if aLo< s && x≥1 then vg rows n s x else 0)>0
        · exfalso;apply hl (oR (by rw[qba];exact ⟨beq_iff_eq.mpr hx1.1,decide_eq_true hx1.2⟩)) (by rw[hx1.1];decide) (by omega)
        · by_cases haf:x≥1∧(if aLo< s && x≥1 then vg rows n s x else 0)>0
          · have hge2:x≥2:=by omega
            have h1':(x:Int)+(if x== 0 then (1:Int) else 0)≥2:=by omega
            have h2':(x:Int)+(y:Int)≥2:=by omega
            have hb1:(decide (x≥1) && decide ((if aLo< s && x≥1 then vg rows n s x else 0)>0))=true:=
             qba _ _ |>.mpr ⟨decide_eq_true haf.1,decide_eq_true haf.2⟩
            simp only[hb1,itt,h1',h2']
          · have hb0:(decide (x≥1) && decide ((if aLo< s && x≥1 then vg rows n s x else 0)>0))=false:=by
             by_cases h1:x≥1
             · have h2:¬((if aLo< s && x≥1 then vg rows n s x else 0)>0):=fun hh=>haf ⟨h1,hh⟩;rw[Bool.and_eq_false_iff];exact oR (decide_eq_false h2)
             · rw[Bool.and_eq_false_iff];exact oL (decide_eq_false h1)
            simp only[hb0,bft,itf]
       rw[hm,hn];ring
lemma vN {M:ℕ} {A:Finset (ZMod M)} {s:ℕ} {z b:ZMod M} :
 b∈pL A s z↔b∈A∧∃ V∈(A.erase b).powersetCard (s - 2),2*b+ ∑ x∈V,x=z:=by
 classical simp only[pL,mf]
lemma vG {M:ℕ} {A:Finset (ZMod M)} {s:ℕ} {z b:ZMod M} :
 b∈tL A s z↔b∈A∧∃ V∈A.powersetCard (s - 2),b∈V∧2*b+ ∑ x∈V,x=z:=by
 classical simp only[tL,mf]
noncomputable def vx {M:ℕ} (A:Finset (ZMod M)) (t r:ℕ):ℕ:=
 A.offDiag.sum fun p=>#((fE A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=t)
noncomputable def zCount {M:ℕ} [NeZero M] (A:Finset (ZMod M)) (s x y:ℕ):ℕ:=
 ((vb A s).filter fun z=>#(pL A s z)=x∧#(tL A s z)=y).card
noncomputable def vM {M:ℕ} [NeZero M] (A:Finset (ZMod M)) (s x:ℕ):ℕ:=
 ((vb A s).filter fun z=>#(pL A s z)=x).sum fun z=>
  #(A.filter fun a=>¬ vh A a s z)
noncomputable def vj {M:ℕ} (A:Finset (ZMod M)) (k:ℕ):ℕ:=
 A.offDiag.sum fun p=>
  #((((A.erase p.1).erase p.2).powersetCard (k - 1)).filter fun V=>
   ¬ vh A p.2 (k+1) (2*p.1+ ∑ x∈V,x))
lemma z62 {M:ℕ} [NeZero M] (A:Finset (ZMod M)) (s:ℕ) :
 ((zL #A s).map fun p=>zCount A s p.1 p.2).sum≤#(vb A s):=by
 have a:(zL #A s).Nodup:=by
  unfold zL;dsimp only;split_ifs with h
  · simp
  · rw[List.nodup_flatMap]
    refine ⟨fun x hx=>List.Nodup.map (fun _ _ he=>by have:=congrArg Prod.snd he;omega) List.nodup_range,
     List.nodup_range.pairwise_of_forall_ne (fun x1 _ x2 _ hne=>fun p h1 h2=>by
      rcases List.mem_map.mp h1 with ⟨_,_,rfl⟩;rcases List.mem_map.mp h2 with ⟨_,_,he⟩;exact hne (congrArg Prod.fst he).symm)⟩
 rw[← List.sum_toFinset _ a];have b:((zL #A s).toFinset:Set (ℕ×ℕ)).PairwiseDisjoint
  (fun p=>(vb A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2):=
  fun p1 _ p2 _ hne=>dl.mpr fun z h1 h2=>
   hne (Prod.ext ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1)
    ((mf.mp h1).2.2.symm.trans (mf.mp h2).2.2))
 dsimp[zCount];rw[← card_biUnion b];exact clc (biUnion_subset.mpr fun _ _ => fsu _ _)
lemma z63 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A) {s:ℕ} (hs2:2≤ s) (hsn:s≤#A) :
 (vb A s).sum (fun z=>#(pL A s z))=#A*Nat.choose (#A - 1) (s - 2):=by
 let S:=A.sigma fun b=>(A.erase b).powersetCard (s - 2)
 have a:#S=#A*Nat.choose (#A - 1) (s - 2):=by
  rw[card_sigma,sum_congr rfl (fun b hb=>by rw[card_powersetCard,cem hb]),
   sct,smul_eq_mul]
 rw[← a];have c:(vb A s).sum (fun z=>#(pL A s z))=#((vb A s).sigma fun z=>pL A s z):=
  (card_sigma _ _).symm
 rw[c];refine (card_bij (fun (p:Σ _:ZMod M,Finset (ZMod M)) _ => (⟨2*p.1+ ∑ x∈p.2,x,p.1⟩:Σ _:ZMod M,ZMod M))
  (fun ⟨b,V⟩ hp=>by
   have ⟨hbA,hV⟩:=msg.mp hp;have d:=(qmp.mp hV).1.trans (es _ _);have ⟨hw,h2b,hws⟩:=vJ hbA d
   rw[(qmp.mp hV).2,show s - 2+2=s by omega] at hw;exact msg.mpr ⟨mf.mpr ⟨mem_univ _,vv b V,hw,⟨b,hbA,h2b⟩,hws⟩,
    vN.mpr ⟨hbA,V,hV,rfl⟩⟩)
  (fun ⟨b1,V1⟩ h1 ⟨b2,V2⟩ h2 heq=>by
   have e:b1=b2:=eq_of_heq (Sigma.mk.inj heq).2;have f:2*b1+ ∑ x∈V1,x=2*b2+ ∑ x∈V2,x:=(Sigma.mk.inj heq).1;subst e;have g:=qmp.mp (msg.mp h1).2;have h:=qmp.mp (msg.mp h2).2;have j:=vH hA (g.1.trans (es _ _)) (h.1.trans (es _ _))
    (g.2.trans h.2.symm) (by linear_combination f)
   subst j;rfl)
  (fun ⟨z,b⟩ hp=>by
   have hm:=vN.mp (msg.mp hp).2;rcases hm with ⟨hbA,V,hV,hz⟩
   exact ⟨⟨b,V⟩,msg.mpr ⟨hbA,hV⟩,by simp[hz]⟩)).symm
lemma z64 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A) {s:ℕ} (hs2:2≤ s) (hsn:s≤#A) :
 (vb A s).sum (fun z=>#(tL A s z))=
  if 1≤ s - 2 then #A*Nat.choose (#A - 1) (s - 3) else 0:=by
 split_ifs with hh
 · let S:=A.sigma fun b=>(A.erase b).powersetCard (s - 3)
   have a:#S=#A*Nat.choose (#A - 1) (s - 3):=by
    rw[card_sigma,sum_congr rfl (fun b hb=>by rw[card_powersetCard,cem hb]),
     sct,smul_eq_mul]
   rw[← a,show (vb A s).sum (fun z=>#(tL A s z))=#((vb A s).sigma fun z=>tL A s z) from (card_sigma _ _).symm];refine (card_bij (fun (p:Σ _:ZMod M,Finset (ZMod M)) _ => (⟨2*p.1+ ∑ x∈insert p.1 p.2,x,p.1⟩:Σ _:ZMod M,ZMod M))
    (fun ⟨b,W⟩ hp=>by
     have ⟨hbA,hW⟩:=msg.mp hp;have ⟨hWE,hWc⟩:=qmp.mp hW;have c:b∉W:=fun h=>(me.mp (hWE h)).1 rfl;have hV:insert b W∈A.powersetCard (s - 2):=qmp.mpr
      ⟨is2 hbA (hWE.trans (es _ _)),by rw[cin c,hWc];omega⟩
     have ⟨hw,h2b,hws⟩:=vJ hbA (qmp.mp hV).1
     rw[(qmp.mp hV).2,show s - 2+2=s by omega] at hw;exact msg.mpr ⟨mf.mpr ⟨mem_univ _,vv b (insert b W),hw,⟨b,hbA,h2b⟩,hws⟩,
      vG.mpr ⟨hbA,insert b W,hV,mem_insert_self b W,rfl⟩⟩)
    (fun ⟨b1,W1⟩ h1 ⟨b2,W2⟩ h2 heq=>by
     have d:b1=b2:=eq_of_heq (Sigma.mk.inj heq).2;have e:2*b1+ ∑ x∈insert b1 W1,x=2*b2+ ∑ x∈insert b2 W2,x:=(Sigma.mk.inj heq).1;subst d;have ⟨hW1E,hW1c⟩:=qmp.mp (msg.mp h1).2;have ⟨hW2E,hW2c⟩:=qmp.mp (msg.mp h2).2;have f:b1∉W1:=fun h=>(me.mp (hW1E h)).1 rfl;have g:b1∉W2:=fun h=>(me.mp (hW2E h)).1 rfl;have j:=vH hA (is2 (msg.mp h1).1 (hW1E.trans (es _ _)))
      (is2 (msg.mp h1).1 (hW2E.trans (es _ _)))
      (by rw[cin f,cin g,hW1c,hW2c])
      (by linear_combination e)
     have k:W1=W2:=by
      have:=congrArg (fun T=>T.erase b1) j
      rwa [erase_insert f,erase_insert g] at this
     subst k;rfl)
    (fun ⟨z,b⟩ hp=>by
     rcases vG.mp (msg.mp hp).2 with ⟨hbA,V,hV,hbV,hz⟩;have ⟨hVA,hVc⟩:=qmp.mp hV;refine ⟨⟨b,V.erase b⟩,msg.mpr ⟨hbA,qmp.mpr
      ⟨erase_subset_erase b hVA,by rw[cem hbV,hVc];omega⟩⟩,
      by simp[insert_erase hbV,hz]⟩)).symm
 · refine sum_eq_zero fun z _ => cez.mpr (eq_empty_iff_forall_notMem.mpr fun b hb=>?_)
   rcases vG.mp hb with ⟨_,V,hV,hbV,_⟩;have l:=qcp.mpr ⟨b,hbV⟩;rw[(qmp.mp hV).2] at l;omega
lemma wx {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {s:ℕ} (hs2:2≤ s) (hsn:s≤#A)
 {z:ZMod M} (hpos:0<#(pL A s z)+#(tL A s z)) :
 (#(pL A s z),#(tL A s z))∈zL #A s:=by
 set x:=#(pL A s z);set y:=#(tL A s z)
 have c:Disjoint (pL A s z) (tL A s z):=dl.mpr fun b hp ht=>by
  rcases vN.mp hp with ⟨_,V,hV,hz⟩;rcases vG.mp ht with ⟨_,W,hW,hbW,hzw⟩;have d:=vH hA ((qmp.mp hV).1.trans (es _ _))
   (qmp.mp hW).1 (by rw[(qmp.mp hV).2,(qmp.mp hW).2])
   (by linear_combination hz - hzw)
  exact (me.mp ((qmp.mp hV).1 (d ▸ hbW))).1 rfl
 have hxy_le:x+y≤#A:=by
  rw[← cud c];refine clc fun b hb=>?_;rcases mu.mp hb with h | h
  · exact (vN.mp h).1
  · exact (vG.mp h).1
 unfold zL;dsimp only;by_cases k:s - 2=0
 · rw[if_pos (by simp[k])]
   have e:y=0:=cez.mpr (eq_empty_iff_forall_notMem.mpr fun b hb=>by
    have ⟨_,V,hV,hbV,_⟩:=vG.mp hb
    have:=qcp.mpr ⟨b,hbV⟩;rw[(qmp.mp hV).2,k] at this;omega)
   have hx_le1:x≤1:=card_le_one.mpr fun b1 h1 b2 h2=>by
    have ⟨hb1A,V1,hV1,hz1⟩:=vN.mp h1;have ⟨hb2A,V2,hV2,hz2⟩:=vN.mp h2
    have f:V1=∅:=cez.mp (by rw[(qmp.mp hV1).2,k])
    have g:V2=∅:=cez.mp (by rw[(qmp.mp hV2).2,k])
    rw[f,sum_empty,az0] at hz1;rw[g,sum_empty,az0] at hz2;exact hinj hb1A hb2A (hz1.trans hz2.symm)
   have:x=1:=by omega
   simp[this,e]
 · rw[if_neg (by simp[k])]
   have hx_le_l:x≤#A - (s - 1):=by
    by_cases hx2:x<2
    · omega
    · have hu:=wQ hA hinj hs2 (by omega:1≤ x)
      have hleA:#(A.filter fun a=>vh A a s z)≤#A:=clc (fsu _ _)
      have j:2≤ x+y:=by omega
      rw[if_pos j] at hu;omega
   refine List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩;by_cases l:x=0
   · refine ⟨y - 1,List.mem_range.mpr (by simp[l];omega),by simp[l];omega⟩
   · refine ⟨y,List.mem_range.mpr (by simp[l];omega),by simp[l]⟩
lemma wX {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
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
  (vb A s).sum (fun z=>f (#(pL A s z),#(tL A s z))):=fun f hf0=>by
  rw[← List.sum_toFinset _ a];have c:((zL #A s).toFinset:Set (ℕ×ℕ)).PairwiseDisjoint
   (fun p=>(vb A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2):=
   fun p1 _ p2 _ hne=>dl.mpr fun z h1 h2=>
    hne (Prod.ext ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1)
     ((mf.mp h1).2.2.symm.trans (mf.mp h2).2.2))
  calc ((zL #A s).toFinset).sum (fun p=>f p*zCount A s p.1 p.2)
      =((zL #A s).toFinset).sum (fun p=>((vb A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2).sum
          fun z=>f (#(pL A s z),#(tL A s z))):=sum_congr rfl fun p _ => by
        rw[sum_congr rfl (fun z hz=>by rw[(mf.mp hz).2.1,(mf.mp hz).2.2]),
            sct,smul_eq_mul,mul_comm];rfl
    _ = (((zL #A s).toFinset).biUnion fun p=>(vb A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2).sum
          (fun z=>f (#(pL A s z),#(tL A s z))):=(sum_biUnion c).symm
    _ = (vb A s).sum (fun z=>f (#(pL A s z),#(tL A s z))):=by
        refine sum_subset (biUnion_subset.mpr fun _ _ => fsu _ _) fun z hz hnot=>?_;by_cases d:0<#(pL A s z)+#(tL A s z)
        · exfalso;apply hnot;exact mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (wx hA hinj hs2 hsn d),mf.mpr ⟨hz,rfl,rfl⟩⟩
        · have h0:(#(pL A s z),#(tL A s z))=(0,0):=Prod.ext (by omega) (by omega)
          rw[h0,hf0]
 exact ⟨(b Prod.fst rfl).trans (z63 hA hs2 hsn),
  (b Prod.snd rfl).trans (z64 hA hs2 hsn)⟩
lemma z67 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {s:ℕ} (hs2:2≤ s) (hsn:s≤#A)
 (i:ℕ) (hi:i≤2) :
 let fi (x y:ℕ):ℕ:=if i=0 then x*(x - 1) / 2 else if i=1 then x*y else y*(y - 1) / 2
 2*((zL #A s).map fun p=>fi p.1 p.2*zCount A s p.1 p.2).sum=
  (([0,1,2]:List ℕ).map fun t=>
   ((List.range (#A / 2+1)).map fun r=>
    if 1≤ r∧2*r+2 - t≤#A then
     vx A t r*iComb (2 - (t:Int)) ((i:Int) - (t:Int))*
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
  (vb A s).sum fun z=>
   if i=0 then #(pL A s z)*(#(pL A s z) - 1)
   else if i=1 then 2*(#(pL A s z)*#(tL A s z))
   else #(tL A s z)*(#(tL A s z) - 1):=by
  rw[← List.sum_toFinset _ c];have j:((zL #A s).toFinset:Set (ℕ×ℕ)).PairwiseDisjoint
   (fun p=>(vb A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2):=
   fun p1 _ p2 _ hne=>dl.mpr fun z h1 h2=>
    hne (Prod.ext ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1)
     ((mf.mp h1).2.2.symm.trans (mf.mp h2).2.2))
  have l:((zL #A s).toFinset).sum (fun p=>fi p.1 p.2*zCount A s p.1 p.2)=
   (vb A s).sum (fun z=>fi #(pL A s z) #(tL A s z)):=by
   calc _ = ((zL #A s).toFinset).sum (fun p=>((vb A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2).sum
           fun z=>fi #(pL A s z) #(tL A s z)):=sum_congr rfl fun p _ => by
         rw[sum_congr rfl (fun z hz=>by rw[(mf.mp hz).2.1,(mf.mp hz).2.2]),
             sct,smul_eq_mul,mul_comm];rfl
     _ = (((zL #A s).toFinset).biUnion fun p=>(vb A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2).sum
           (fun z=>fi #(pL A s z) #(tL A s z)):=(sum_biUnion j).symm
     _ = _:=sum_subset (biUnion_subset.mpr fun _ _ => fsu _ _) fun z hz hnot=>by
         by_cases hpos:0<#(pL A s z)+#(tL A s z)
         · exfalso;apply hnot;exact mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (wx hA hinj hs2 hsn hpos),mf.mpr ⟨hz,rfl,rfl⟩⟩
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
   rcases vN.mp hp with ⟨_,V,hV,hz⟩;rcases vG.mp ht with ⟨_,W,hW,hbW,hzw⟩;have v:=vH hA ((qmp.mp hV).1.trans (es _ _))
    (qmp.mp hW).1 (by rw[(qmp.mp hV).2,(qmp.mp hW).2])
    (by linear_combination hz - hzw)
   exact (me.mp ((qmp.mp hV).1 (v ▸ hbW))).1 rfl
 have w:2*((zL #A s).map fun p=>fi p.1 p.2*zCount A s p.1 p.2).sum=
  #((vb A s).sigma fun z=>A.offDiag.filter fun p=>okPair z p):=by
  rw[e,card_sigma];refine sum_congr rfl fun z _ => ?_
  set P:=pL A s z;set T:=tL A s z
  have hc:P⊆A:=fun b hb=>(vN.mp hb).1;have hg:T⊆A:=fun b hb=>(vG.mp hb).1;have hh:=o z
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
  intro ⟨b,a⟩ row hp hrow;have ⟨hbA,haA,hba⟩:=mo.mp hp;have br:=(vc hA hinj hbA haA hba).1 row hrow;have ⟨hb_nQ,ha_nP⟩:=vF hA hbA haA hba hrow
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
     vx A t r*iComb (2 - (t:Int)) ((i:Int) - (t:Int))*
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
    · intro hr;have br:=(vc hA hinj hbA haA hba).1 row hr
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
       have ⟨hf,hrc,htc⟩:=mf.mp hrow;have br:=(vc hA hinj hbA haA hba).1 row hf
       exact hdx ⟨by have:=br.2.2.2.2.2.1;omega,by have:=br.2.2.2.2.2.2.2;omega⟩
     rw[hbj,card_empty,zero_mul]
  rw[sum_congr rfl hbp];have hbs:∀ (L:List ℕ) (f:ZMod M×ZMod M→ℕ→ℕ),
   A.offDiag.sum (fun p=>(L.map (f p)).sum)=(L.map fun t=>A.offDiag.sum (fun p=>f p t)).sum:=fun L f=>by
   induction L with
   | nil=>simp
   | cons a tl ih=>simp only[qmc,qsc,sad,ih]
  rw[hbs];refine congrArg List.sum (mcl fun t _ => ?_);rw[hbs];refine congrArg List.sum (mcl fun r _ => ?_);split_ifs <;> [simp[vx,sum_mul];simp]
 rw[w,hbo];refine card_bij (fun ⟨z,⟨b,a⟩⟩ hp=>
  let Vb:=if h:∃ V∈A.powersetCard (s - 2),2*b+ ∑ x∈V,x=z then Classical.choose h else ∅
  let Va:=if h:∃ V∈A.powersetCard (s - 2),2*a+ ∑ x∈V,x=z then Classical.choose h else ∅
  ⟨(b,a),⟨(Vb\Va,Va\Vb),Vb∩Va⟩⟩)
  (fun ⟨z,⟨b,a⟩⟩ hp=>by
   have ⟨hzK,hpf⟩:=msg.mp hp;have ⟨hodd,hok⟩:=mf.mp hpf;have ⟨hbA,haA,hba⟩:=mo.mp hodd
   have hbt:∀ u∈A,(isP u z∨isT u z)→∃ V∈A.powersetCard (s - 2),2*u+ ∑ x∈V,x=z∧(u∈V↔isT u z):=fun u _ hor=>by
    rcases hor with hp' | ht'
    · have ⟨_,V,hV,hz⟩:=vN.mp hp'
      refine ⟨V,qmp.mpr ⟨(qmp.mp hV).1.trans (es _ _),(qmp.mp hV).2⟩,hz,
       ⟨fun h=>absurd h (fun h=>(me.mp ((qmp.mp hV).1 h)).1 rfl),
        fun ht'' =>absurd ht'' (dl.mp (o z) hp')⟩⟩
    · have ⟨_,V,hV,huV,hz⟩:=vG.mp ht';exact ⟨V,hV,hz,⟨fun _ => ht',fun _ => huV⟩⟩
   have hbu:isP b z∨isT b z:=by dsimp[okPair] at hok;split_ifs at hok <;> tauto
   have hbw:isP a z∨isT a z:=by dsimp[okPair] at hok;split_ifs at hok <;> tauto
   have hbx:∃ V∈A.powersetCard (s - 2),2*b+ ∑ x∈V,x=z:=let ⟨V,h1,h2,_⟩:=hbt b hbA hbu;⟨V,h1,h2⟩
   have hby:∃ V∈A.powersetCard (s - 2),2*a+ ∑ x∈V,x=z:=let ⟨V,h1,h2,_⟩:=hbt a haA hbw;⟨V,h1,h2⟩
   set Vb:=Classical.choose hbx;set Va:=Classical.choose hby
   have hVb:=ccs hbx;have hVa:=ccs hby
   have hcb:=(qmp.mp hVb.1).1;have hcc:=(qmp.mp hVb.1).2;have hcd:=(qmp.mp hVa.1).1;have hce:=(qmp.mp hVa.1).2
   have hcf:b∈Vb↔isT b z:=by
    rcases hbt b hbA hbu with ⟨V',hV',hz',hiff⟩
    have v:Vb=V':=vH hA hcb (qmp.mp hV').1 (hcc.trans (qmp.mp hV').2.symm) (by linear_combination hVb.2 - hz')
    rw[v];exact hiff
   have hcg:a∈Va↔isT a z:=by
    rcases hbt a haA hbw with ⟨V',hV',hz',hiff⟩
    have v:Va=V':=vH hA hcd (qmp.mp hV').1 (hce.trans (qmp.mp hV').2.symm) (by linear_combination hVa.2 - hz')
    rw[v];exact hiff
   have hch:#(Vb\Va)=#(Va\Vb):=by
    have h1:=card_sdiff_add_card_inter Vb Va;have h2:=card_sdiff_add_card_inter Va Vb;rw[inter_comm] at h2;rw[hcc] at h1;rw[hce] at h2;omega
   have hci:2*b+ ∑ x∈Vb\Va,x=2*a+ ∑ x∈Va\Vb,x:=by
    have h1:=sum_sdiff (inter_subset_left (s₁:=Vb) (s₂:=Va)) (f:=id);have h2:=sum_sdiff (inter_subset_right (s₁:=Vb) (s₂:=Va)) (f:=id);rw[sdiff_inter_self_left] at h1;rw[sdiff_inter_self_right] at h2;dsimp[id] at h1 h2;linear_combination hVb.2 - hVa.2+h1 - h2
   have hcj:(Vb\Va).Nonempty:=by
    by_contra he;rw[nne2] at he
    have hQ0:Va\Vb=∅:=cez.mp (by rw[← hch,he,card_empty])
    rw[he,hQ0,sum_empty,az0,az0] at hci;exact hba (hinj hbA haA hci)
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
    · rcases vN.mp hp' with ⟨_,V,hV,hz⟩;exact ⟨V,qmp.mpr ⟨(qmp.mp hV).1.trans (es _ _),(qmp.mp hV).2⟩,hz⟩
    · rcases vG.mp ht' with ⟨_,V,hV,_,hz⟩;exact ⟨V,hV,hz⟩
   have hde:∃ V∈A.powersetCard (s - 2),2*b1+ ∑ x∈V,x=z2:=by
    have:isP b1 z2∨isT b1 z2:=by dsimp[okPair] at hdc;split_ifs at hdc <;> tauto
    rcases this with hp' | ht'
    · rcases vN.mp hp' with ⟨_,V,hV,hz⟩;exact ⟨V,qmp.mpr ⟨(qmp.mp hV).1.trans (es _ _),(qmp.mp hV).2⟩,hz⟩
    · rcases vG.mp ht' with ⟨_,V,hV,_,hz⟩;exact ⟨V,hV,hz⟩
   simp only[dif_pos hdd,dif_pos hde] at hda
   have hdf:z1=z2:=by rw[← (ccs hdd).2,← (ccs hde).2,hda]
   subst hdf;rfl)
  (fun ⟨⟨b,a⟩,⟨⟨P,Q⟩,C⟩⟩ hs=>by
   have ⟨hodd,hs2' ⟩:=msg.mp hs;have ⟨hfe,hC⟩:=msg.mp hs2';have ⟨hbA,haA,hba⟩:=mo.mp hodd;have br:=(vc hA hinj hbA haA hba).1 (P,Q) hfe;dsimp only[validC] at hC;by_cases hcn:#P≤ s - 2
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
   have hdl:Vb∈A.powersetCard (s - 2):=qmp.mpr ⟨hcb,hcc⟩;have hdm:Va∈A.powersetCard (s - 2):=qmp.mpr ⟨hcd,hce⟩;have ⟨hw,h2b,hws⟩:=vJ hbA hcb
   rw[hcc,show s - 2+2=s by omega] at hw;have hzK:z∈vb A s:=mf.mpr ⟨mem_univ _,vv b Vb,hw,⟨b,hbA,h2b⟩,hws⟩
   have hdo:(isP b z↔b∉Vb)∧(isT b z↔b∈Vb):=by
    constructor
    · constructor
      · intro hp' hbV;exact absurd (vG.mpr ⟨hbA,Vb,hdl,hbV,rfl⟩) (dl.mp (o z) hp')
      · intro hbn;exact vN.mpr ⟨hbA,Vb,qmp.mpr ⟨fun x hx=>me.mpr ⟨fun h=>hbn (h ▸ hx),hcb hx⟩,hcc⟩,rfl⟩
    · constructor
      · intro ht';have ⟨_,V',hV',hbV',hz' ⟩:=vG.mp ht'
        rwa [vH hA hcb (qmp.mp hV').1 (hcc.trans (qmp.mp hV').2.symm) (by linear_combination -hz')]
      · intro hbV;exact vG.mpr ⟨hbA,Vb,hdl,hbV,rfl⟩
   have hdp:(isP a z↔a∉Va)∧(isT a z↔a∈Va):=by
    constructor
    · constructor
      · intro hp' haV;exact absurd (vG.mpr ⟨haA,Va,hdm,haV,hdk⟩) (dl.mp (o z) hp')
      · intro han;exact vN.mpr ⟨haA,Va,qmp.mpr ⟨fun x hx=>me.mpr ⟨fun h=>han (h ▸ hx),hcd hx⟩,hce⟩,hdk⟩
    · constructor
      · intro ht';have ⟨_,V',hV',haV',hz' ⟩:=vG.mp ht'
        rwa [vH hA hcd (qmp.mp hV').1 (hce.trans (qmp.mp hV').2.symm) (by linear_combination hdk - hz')]
      · intro haV;exact vG.mpr ⟨haA,Va,hdm,haV,hdk⟩
   have hok:okPair z (b,a):=by
    dsimp[okPair]
    have h1:(if b∈C∨b∈P then (1:ℕ) else 0)=if b∈Vb then 1 else 0:=by congr 1;exact propext (by simp[Vb,or_comm])
    have h2:(if a∈C∨a∈Q then (1:ℕ) else 0)=if a∈Va then 1 else 0:=by congr 1;exact propext (by simp[Va,or_comm])
    rw[h1,h2] at hmi;by_cases hbv:b∈Vb <;> by_cases hav:a∈Va <;> simp[hbv,hav] at hmi ⊢
    · subst hmi;exact ⟨hdo.2.mpr hbv,hdp.2.mpr hav⟩
    · subst hmi;exact oR ⟨hdo.2.mpr hbv,hdp.1.mpr hav⟩
    · subst hmi;exact oL ⟨hdo.1.mpr hbv,hdp.2.mpr hav⟩
    · subst hmi;exact ⟨hdo.1.mpr hbv,hdp.1.mpr hav⟩
   have hbx:∃ V∈A.powersetCard (s - 2),2*b+ ∑ x∈V,x=z:=⟨Vb,hdl,rfl⟩;have hby:∃ V∈A.powersetCard (s - 2),2*a+ ∑ x∈V,x=z:=⟨Va,hdm,hdk⟩;have hdr:Classical.choose hbx=Vb:=vH hA (qmp.mp (ccs hbx).1).1 hcb
    ((qmp.mp (ccs hbx).1).2.trans hcc.symm) (by linear_combination (ccs hbx).2)
   have hds:Classical.choose hby=Va:=vH hA (qmp.mp (ccs hby).1).1 hcd
    ((qmp.mp (ccs hby).1).2.trans hce.symm) (by linear_combination (ccs hby).2 - hdk)
   refine ⟨⟨z,(b,a)⟩,msg.mpr ⟨hzK,mf.mpr ⟨hodd,hok⟩⟩,?_⟩;simp only[dif_pos hbx,dif_pos hby,hdr,hds]
   have hdt:Vb\Va=P:=by ext x;simp only[Vb,Va,msd,mu];constructor;rintro ⟨h | h,hn⟩;exact h;exact absurd (oR h) hn;intro h;exact ⟨oL h,fun ho=>ho.elim (dl.mp br.2.2.1 h) (dl.mp hPC h)⟩
   have hdu:Va\Vb=Q:=by ext x;simp only[Vb,Va,msd,mu];constructor;rintro ⟨h | h,hn⟩;exact h;exact absurd (oR h) hn;intro h;exact ⟨oL h,fun ho=>ho.elim (disjoint_right.mp br.2.2.1 h) (dl.mp hQC h)⟩
   have hcz:Vb∩Va=C:=by ext x;simp only[Vb,Va,mem_inter,mu];constructor;rintro ⟨h1 | h1,h2 | h2⟩;exact absurd h2 (dl.mp br.2.2.1 h1);exact h2;exact h1;exact h1;intro h;exact ⟨oR h,oR h⟩
   rw[hdt,hdu,hcz])
lemma wT (n s:ℕ):(zL n s).Nodup:=by
 unfold zL;dsimp only;split_ifs with h
 · simp
 · rw[List.nodup_flatMap]
   refine ⟨fun x _ => List.Nodup.map (fun _ _ he=>by have:=congrArg Prod.snd he;omega) List.nodup_range,
    List.nodup_range.pairwise_of_forall_ne (fun x1 _ x2 _ hne=>fun p h1 h2=>by
     rcases List.mem_map.mp h1 with ⟨_,_,rfl⟩;rcases List.mem_map.mp h2 with ⟨_,_,he⟩;exact hne (congrArg Prod.fst he).symm)⟩
lemma z69 {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {s:ℕ} (hs2:2≤ s) (hsn:s≤#A)
 {x:ℕ} (hx:x∈xV #A s) :
 vM A s x≤
  ((zL #A s).map fun p=>
   if p.1=x then (#A - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0))*zCount A s p.1 p.2
   else 0).sum:=by
 have hx1:1≤ x:=by
  unfold xV at hx;dsimp only at hx;split_ifs at hx with h
  · simp at hx;omega
  · rcases List.mem_map.mp hx with ⟨_,_,rfl⟩;omega
 have b:∀ z∈(vb A s).filter (fun z=>#(pL A s z)=x),
  #(A.filter fun a=>¬ vh A a s z)≤
   #A - (s - 2) - x - (if 2≤ x+#(tL A s z) then 1 else 0):=fun z hz=>by
  have c:=(mf.mp hz).2
  have d:=wQ hA hinj hs2 (by omega:1≤#(pL A s z))
  rw[c] at d;have hpart:=card_filter_add_card_filter_not (s:=A) (p:=fun a=>vh A a s z);omega
 calc vM A s x
     ≤((vb A s).filter fun z=>#(pL A s z)=x).sum fun z=>
         #A - (s - 2) - x - (if 2≤ x+#(tL A s z) then 1 else 0):=sum_le_sum b
   _ = ((zL #A s).map fun p=>
         if p.1=x then (#A - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0))*zCount A s p.1 p.2
         else 0).sum:=by
       rw[← List.sum_toFinset _ (wT #A s)];have e:((zL #A s).toFinset:Set (ℕ×ℕ)).PairwiseDisjoint
           (fun p=>(vb A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2):=
         fun p1 _ p2 _ hne=>dl.mpr fun z h1 h2=>
           hne (Prod.ext ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1)
             ((mf.mp h1).2.2.symm.trans (mf.mp h2).2.2))
       have f:((vb A s).filter fun z=>#(pL A s z)=x)=
           ((zL #A s).toFinset.filter fun p=>p.1=x).biUnion
             fun p=>(vb A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2:=by
         ext z;simp only[mf,mem_biUnion,List.mem_toFinset];constructor
         · rintro ⟨hzK,c⟩;refine ⟨(x,#(tL A s z)),⟨?_,rfl⟩,hzK,c,rfl⟩
           have g:=wx hA hinj hs2 hsn (by omega:0<#(pL A s z)+#(tL A s z))
           rwa [c] at g
         · rintro ⟨p,⟨_,k⟩,hzK,h1,_⟩;exact ⟨hzK,h1.trans k⟩
       rw[f,sum_biUnion (fun p1 h1 p2 h2 hne=>e (mf.mp h1).1 (mf.mp h2).1 hne),
           sum_filter]
       refine sum_congr rfl fun p _ => ?_;by_cases k:p.1=x
       · rw[if_pos k]
         have j: ∑ z∈(vb A s).filter (fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2),
             (#A - (s - 2) - x - if 2≤ x+#(tL A s z) then 1 else 0)=
           ∑ _z∈(vb A s).filter (fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2),
             (#A - (s - 2) - x - if 2≤ x+p.2 then 1 else 0):=
           sum_congr rfl fun z hz=>by rw[(mf.mp hz).2.2]
         rw[j,sct,smul_eq_mul,mul_comm];dsimp only[zCount];rw[k,if_pos rfl]
       · rw[if_neg k];simp[k]
lemma wZ {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {s:ℕ} (hs2:2≤ s) (hsn:s≤#A) :
 ((xV #A s).map fun x=>vM A s x).sum+#A*Nat.choose (#A - 1) (s - 2)+#A*#(vb A (s - 1))≤
 #A*#(vb A s):=by
 have hL3:=z40 hA hs2 hsn
 have b:(xV #A s).Nodup:=by
  unfold xV;dsimp only;split_ifs with h
  · simp
  · exact List.Nodup.map (fun _ _ he=>by omega) List.nodup_range
 have hle:((xV #A s).map fun x=>vM A s x).sum≤(vb A s).sum fun z=>#(A.filter fun a=>¬ vh A a s z):=by
  rw[← List.sum_toFinset _ b];have c:((xV #A s).toFinset:Set ℕ).PairwiseDisjoint
   (fun x=>(vb A s).filter fun z=>#(pL A s z)=x):=
   fun x1 _ x2 _ hne=>dl.mpr fun z h1 h2=>
    hne ((mf.mp h1).2.symm.trans (mf.mp h2).2)
  dsimp[vM];rw[← sum_biUnion c];exact Finset.sum_le_sum_of_subset (biUnion_subset.mpr fun _ _ => fsu _ _)
 omega
lemma z6b {M:ℕ} [NeZero M] {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {s:ℕ} (hs2:2≤ s) (hsn:s≤#A) :
 vj A (s - 1)=((xV #A s).map fun x=>x*vM A s x).sum:=by
 have c:(xV #A s).Nodup:=by
  unfold xV;dsimp only;split_ifs with h
  · simp
  · exact List.Nodup.map (fun _ _ he=>by omega) List.nodup_range
 have d:((xV #A s).map fun x=>x*vM A s x).sum=
  (vb A s).sum fun z=>#(pL A s z)*#(A.filter fun a=>¬ vh A a s z):=by
  rw[← List.sum_toFinset _ c];have e:((xV #A s).toFinset:Set ℕ).PairwiseDisjoint
   (fun x=>(vb A s).filter fun z=>#(pL A s z)=x):=
   fun x1 _ x2 _ hne=>dl.mpr fun z h1 h2=>
    hne ((mf.mp h1).2.symm.trans (mf.mp h2).2)
  calc _ = ((xV #A s).toFinset).sum fun x=>((vb A s).filter fun z=>#(pL A s z)=x).sum
            fun z=>#(pL A s z)*#(A.filter fun a=>¬ vh A a s z):=
          sum_congr rfl fun x _ => by
            dsimp[vM];rw[mul_sum]
            exact sum_congr rfl fun z hz=>by rw[(mf.mp hz).2]
    _ = (((xV #A s).toFinset).biUnion fun x=>(vb A s).filter fun z=>#(pL A s z)=x).sum
          fun z=>#(pL A s z)*#(A.filter fun a=>¬ vh A a s z):=(sum_biUnion e).symm
    _ = _:=sum_subset (biUnion_subset.mpr fun _ _ => fsu _ _) fun z hz hnot=>by
          by_cases hx0:#(pL A s z)=0
          · rw[hx0,zero_mul]
          · exfalso;apply hnot
            have f:=wx hA hinj hs2 hsn (by omega:0<#(pL A s z)+#(tL A s z))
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
   ¬ vh A p.2 (s - 1+1) (2*p.1+ ∑ x∈V,x)
 let Rset:=(vb A s).sigma fun z=>pL A s z×ˢ (A.filter fun a=>¬ vh A a s z)
 have j:vj A (s - 1)=#Lset:=(card_sigma _ _).symm
 have k:(vb A s).sum (fun z=>#(pL A s z)*#(A.filter fun a=>¬ vh A a s z))=#Rset:=by
  rw[card_sigma];exact sum_congr rfl fun _ _ => (card_product _ _).symm
 rw[j,k];refine card_bij (fun ⟨p,V⟩ _ => ⟨2*p.1+ ∑ x∈V,x,(p.1,p.2)⟩)
  (fun ⟨⟨b,a⟩,V⟩ h=>by
   have ⟨hodd,hf⟩:=msg.mp h;have ⟨hbA,haA,_⟩:=mo.mp hodd;have ⟨hVp,hnu⟩:=mf.mp hf;have ⟨y,hVc⟩:=qmp.mp hVp
   have l:#V=s - 2:=by omega
   have m:V∈(A.erase b).powersetCard (s - 2):=qmp.mpr
    ⟨fun x hx=>me.mpr ⟨(me.mp (qme (y hx))).1,
     qme (qme (y hx))⟩,l ⟩
   have ⟨hw,h2b,hws⟩:=vJ hbA (y.trans ((es _ _).trans (es _ _)))
   rw[l,show s - 2+2=s by omega] at hw
   have n:¬ vh A a s (2*b+ ∑ x∈V,x):=by rwa [show s - 1+1=s by omega] at hnu
   exact msg.mpr ⟨mf.mpr ⟨mem_univ _,vv b V,hw,⟨b,hbA,h2b⟩,hws⟩,
    mem_product.mpr ⟨vN.mpr ⟨hbA,V,m,rfl⟩,mf.mpr ⟨haA,n ⟩⟩⟩)
  (fun ⟨⟨b1,a1⟩,V1⟩ h1 ⟨⟨b2,a2⟩,V2⟩ h2 heq=>by
   have o:2*b1+ ∑ x∈V1,x=2*b2+ ∑ x∈V2,x:=(Sigma.mk.inj heq).1;have q:(b1,a1)=(b2,a2):=eq_of_heq (Sigma.mk.inj heq).2;have ⟨hb_eq,ha_eq⟩:=Prod.mk.inj q;subst hb_eq ha_eq;have r:=qmp.mp (mf.mp (msg.mp h1).2).1;have t:=qmp.mp (mf.mp (msg.mp h2).2).1;have u:=vH hA (r.1.trans ((es _ _).trans (es _ _)))
    (t.1.trans ((es _ _).trans (es _ _)))
    (r.2.trans t.2.symm) (by linear_combination o)
   subst u;rfl)
  (fun ⟨z,⟨b,a⟩⟩ h=>by
   have ⟨_,hp⟩:=msg.mp h;have ⟨hbP,haU⟩:=mem_product.mp hp;rcases vN.mp hbP with ⟨hbA,V,m,hz⟩;have ⟨haA,hnu⟩:=mf.mp haU;have ⟨hw,h2b,hws⟩:=vJ hbA ((qmp.mp m).1.trans (es _ _))
   rw[(qmp.mp m).2,show s - 2+2=s by omega] at hw
   have v:b≠ a:=fun he=>hnu ⟨vv b V,hw,by subst he;unfold vv;simp;split_ifs <;> omega,hws.trans hz⟩
   have w:a∉V:=fun haV=>hnu ⟨vv b V,hw,by unfold vv;simp[haV],hws.trans hz⟩
   have y:V⊆(A.erase b).erase a:=fun x hx=>
    me.mpr ⟨fun he=>w (he ▸ hx),(qmp.mp m).1 hx⟩
   refine ⟨⟨(b,a),V⟩,msg.mpr ⟨mo.mpr ⟨hbA,haA,v⟩,
    mf.mpr ⟨qmp.mpr ⟨y,by rw[(qmp.mp m).2];omega⟩,
     by rwa [show s - 1+1=s by omega,hz]⟩⟩,by simp[hz]⟩)
lemma wR {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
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
  have:=qcp.mpr ⟨b,hbW⟩;omega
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
lemma wM {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {k:ℕ} (hk1:1≤ k) (hkn:k≤#A - 1) :
 let edges:=A.offDiag.sigma fun p=>
  (((A.erase p.1).erase p.2).powersetCard (k - 1)).filter fun V=>z0 A (insert p.1 V) p.1 p.2=true;
 #edges=((List.range (#A / 2+1)).map fun r=>
  if 1≤ r∧2*r+2≤#A then vx A 0 r*iComb ((#A:Int) - 2 - 2*(r:Int)) ((k:Int) - 1 - (r:Int))
  else 0).sum∧
 edges.sum (fun ⟨p,V⟩=>
  if h:∃ W⊆(A.erase p.1).erase p.2,#W=#V∧2*p.1+ ∑ x∈V,x=2*p.2+ ∑ x∈W,x
  then #(V\Classical.choose h) else 0)=
 ((List.range (#A / 2+1)).map fun r=>
  if 1≤ r∧2*r+2≤#A then r*vx A 0 r*iComb ((#A:Int) - 2 - 2*(r:Int)) ((k:Int) - 1 - (r:Int))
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
   if 1≤ r∧2*r+2≤#A then w r*vx A 0 r*iComb ((#A:Int) - 2 - 2*(r:Int)) ((k:Int) - 1 - (r:Int))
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
       have:=qcp.mpr ⟨p.1,hbW⟩;omega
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
        have:=qcp.mpr ⟨p.1,hbW⟩;omega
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
      rw[he',hQ0,sum_empty,az0,az0] at y;exact hba (hinj hbA haA y)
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
     have ⟨hodd,hs2' ⟩:=msg.mp hs;have ⟨hrow,hC⟩:=msg.mp hs2';have ⟨hc,hd,hle_k⟩:=mf.mp hrow;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have br:=(vc hA hinj hbA haA hba).1 (P,Q) hc;have ⟨hb_nQ,ha_nP⟩:=vF hA hbA haA hba hc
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
     have u:∃ W' ⊆(A.erase p.1).erase p.2,#W' =#V∧2*p.1+ ∑ x∈V,x=2*p.2+ ∑ x∈W',x:=⟨W,hv,hy,hz⟩;have hWeq:Classical.choose u=W:=vH hA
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
        have:=qcp.mpr ⟨p.1,hbW⟩;omega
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
    intro row hrow;have ⟨hc,hd,hrk⟩:=mf.mp hrow;have br:=(vc hA hinj hbA haA hba).1 row hc;have ⟨hb_nQ,ha_nP⟩:=vF hA hbA haA hba hc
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
    · rintro ⟨hc,hd,hrk⟩;have br:=(vc hA hinj hbA haA hba).1 row hc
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
       have ⟨hc,hrc,hd,_⟩:=mf.mp hrow;have br:=(vc hA hinj hbA haA hba).1 row hc
       exact haq ⟨by have:=br.2.2.2.2.2.1;omega,by have:=br.2.2.2.2.2.2.2;omega⟩
     rw[hemp,card_empty,zero_mul]
  rw[sum_congr rfl hpt];have hap:∀ (L:List ℕ) (f:ZMod M×ZMod M→ℕ→ℕ),
   A.offDiag.sum (fun p=>(L.map (f p)).sum)=(L.map fun r=>A.offDiag.sum (fun p=>f p r)).sum:=fun L f=>by
   induction L with | nil=>simp | cons a tl ih=>simp only[qmc,qsc,sad,ih]
  rw[hap];refine congrArg List.sum (mcl fun r _ => ?_);split_ifs <;> [simp[vx,mul_sum,sum_mul,mul_assoc];simp]
 exact ⟨by
  have h1:=b (fun _ => 1);have hL:edges.sum (fun ⟨p,V⟩=>
   if h:∃ W⊆(A.erase p.1).erase p.2,#W=#V∧2*p.1+ ∑ x∈V,x=2*p.2+ ∑ x∈W,x
   then 1 else 0)=#edges:=by
   rw[card_eq_sum_ones];refine sum_congr rfl fun ⟨p,V⟩ he=>?_;have ⟨hodd,hf⟩:=msg.mp he;have ⟨hVp,haa⟩:=mf.mp hf;have ⟨hbA,haA,_⟩:=mo.mp hodd;have d:=(qmp.mp hVp).1;have e:p.1∉V:=fun h=>(me.mp (qme (d h))).1 rfl;rcases of_decide_eq_true haa with ⟨W,hWA,hy,hz⟩;rw[erase_insert e] at hy hz;have g:=wR hA hbA haA d hWA hy hz;exact dif_pos ⟨W,fun x hx=>me.mpr ⟨(me.mp (hWA hx)).1,me.mpr ⟨fun h=>g (h ▸ hx),qme (hWA hx)⟩⟩,hy,hz⟩
  rw[← hL];simpa using h1,b id⟩
lemma z6e {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 {k:ℕ} (hk1:1≤ k) (hkn:k≤#A - 1) :
 let edges:=A.offDiag.sigma fun p=>
  (((A.erase p.1).erase p.2).powersetCard (k - 1)).filter fun V=>z0 A (insert p.1 V) p.1 p.2=true;
 #A*(#A - 1)*Nat.choose (#A - 2) (k - 1)≤ vj A k+vj A (#A - k)+#edges:=by
 intro edges;have c:vj A (#A - k)=A.offDiag.sum fun p=>
  #((((A.erase p.1).erase p.2).powersetCard (k - 1)).filter fun V=>
   ¬ vh A p.1 (#A - k+1) (2*p.2+ ∑ x∈((A.erase p.1).erase p.2)\V,x)):=by
  unfold vj;refine (sum_bij (fun p _ => p.swap)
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
 refine le_trans (sum_le_sum fun p hp=>?_) (by unfold vj;rw[← sad,← sad])
 · obtain ⟨b,a⟩:=p;have ⟨hbA,haA,hba⟩:=mo.mp hp
   set S:=((A.erase b).erase a).powersetCard (k - 1)
   have q:S⊆(S.filter fun V=>¬ vh A a (k+1) (2*b+ ∑ x∈V,x))∪
    (S.filter fun V=>¬ vh A b (#A - k+1) (2*a+ ∑ x∈((A.erase b).erase a)\V,x))∪
    (S.filter fun V=>z0 A (insert b V) b a=true):=fun V hV=>by
    simp only[mu,mf];by_cases h1:vh A a (k+1) (2*b+ ∑ x∈V,x)
    · by_cases h2:vh A b (#A - k+1) (2*a+ ∑ x∈((A.erase b).erase a)\V,x)
      · exact oR ⟨hV,z41 hA hbA haA hba hk1 hkn hV h1 h2⟩
      · exact oL (oR ⟨hV,h2⟩)
    · exact oL (oL ⟨hV,h1⟩)
   exact (clc q).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
lemma z6f {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 {k:ℕ} (hk2:2≤ k) (hkn:k≤#A - 1) :
 let edges:=A.offDiag.sigma fun p=>
  (((A.erase p.1).erase p.2).powersetCard (k - 1)).filter fun V=>z0 A (insert p.1 V) p.1 p.2=true;
 (k - 1)*vj A k+
  edges.sum (fun ⟨p,V⟩=>
   if h:∃ W⊆(A.erase p.1).erase p.2,#W=#V∧2*p.1+ ∑ x∈V,x=2*p.2+ ∑ x∈W,x
   then #(V\Classical.choose h) else 0)≤
 (#A - k)*vj A (k - 1):=by
 intro edges;have c:(#A - k)*vj A (k - 1)=
  A.offDiag.sum fun p=>
   (((A.erase p.1).erase p.2).powersetCard (k - 1)).sum fun V=>
    #(V.filter fun u=>¬ vh A p.2 k (2*p.1+ ∑ x∈V.erase u,x)):=by
  unfold vj;rw[mul_sum];refine sum_congr rfl fun ⟨b,a⟩ hp=>?_;have ⟨hbA,haA,hba⟩:=mo.mp hp
  set E:=(A.erase b).erase a
  have d:#E=#A - 2:=by
   rw[cem (me.mpr ⟨hba.symm,haA⟩),cem hbA];omega
  rw[show k - 1 - 1=k - 2 by omega,show k - 1+1=k by omega]
  calc (#A - k)*#((E.powersetCard (k - 2)).filter fun V' =>¬ vh A a k (2*b+ ∑ x∈V',x))
      =((E.powersetCard (k - 2)).filter fun V' =>¬ vh A a k (2*b+ ∑ x∈V',x)).sum fun V' =>#(E\V'):=by
        rw[sum_congr rfl (fun V' hV' =>show #(E\V')=#A - k by
              have e:=csa (qmp.mp (mf.mp hV').1).1;rw[(qmp.mp (mf.mp hV').1).2,d] at e;omega),
            sct,smul_eq_mul,mul_comm]
    _ = #(((E.powersetCard (k - 2)).filter fun V' =>¬ vh A a k (2*b+ ∑ x∈V',x)).sigma fun V' =>E\V'):=(card_sigma _ _).symm
    _ = #((E.powersetCard (k - 1)).sigma fun V=>V.filter fun u=>¬ vh A a k (2*b+ ∑ x∈V.erase u,x)):=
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
 rw[c];have l:(k - 1)*vj A k+
  edges.sum (fun ⟨p,V⟩=>
   if h:∃ W⊆(A.erase p.1).erase p.2,#W=#V∧2*p.1+ ∑ x∈V,x=2*p.2+ ∑ x∈W,x
   then #(V\Classical.choose h) else 0)=
  A.offDiag.sum fun p=>
   (((A.erase p.1).erase p.2).powersetCard (k - 1)).sum fun V=>
    (if ¬ vh A p.2 (k+1) (2*p.1+ ∑ x∈V,x) then k - 1 else 0)+
    (if h:∃ W⊆(A.erase p.1).erase p.2,#W=#V∧2*p.1+ ∑ x∈V,x=2*p.2+ ∑ x∈W,x
     then #(V\Classical.choose h) else 0):=by
  rw[sum_sigma];unfold vj;rw[mul_sum,← sad];refine sum_congr rfl fun ⟨b,a⟩ hp=>?_;rw[sad];congr 1
  · rw[← sum_filter (s:=((A.erase b).erase a).powersetCard (k - 1)),sct,smul_eq_mul,mul_comm]
  · rw[sum_filter]
    refine sum_congr rfl fun V hV=>?_;dsimp only;split_ifs with hadj hW hW2
    · rfl
    · exfalso;apply hW
      have n:=(qmp.mp hV).1;have o:b∉V:=fun h=>(me.mp (qme (n h))).1 rfl;rcases of_decide_eq_true hadj with ⟨W,hWA,hWc,hWs⟩;rw[erase_insert o] at hWc hWs;have ⟨hbA,haA,_⟩:=mo.mp hp;have q:=wR hA hbA haA n hWA hWc hWs;exact ⟨W,fun x hx=>me.mpr ⟨(me.mp (hWA hx)).1,me.mpr ⟨fun h=>q (h ▸ hx),qme (hWA hx)⟩⟩,hWc,hWs⟩
    · exfalso;apply hadj
      rcases hW2 with ⟨W,hWE,hWc,hWs⟩;have n:=(qmp.mp hV).1;have o:b∉V:=fun h=>(me.mp (qme (n h))).1 rfl
      exact decide_eq_true ⟨W,fun x hx=>me.mpr ⟨(me.mp (hWE hx)).1,qme (qme (hWE hx))⟩,by rwa [erase_insert o],by rwa [erase_insert o]⟩
    · rfl
 rw[l];refine sum_le_sum fun ⟨b,a⟩ hp=>sum_le_sum fun V hV=>?_;have ⟨hbA,haA,_⟩:=mo.mp hp;have ⟨n,hVc⟩:=qmp.mp hV;by_cases hu:vh A a (k+1) (2*b+ ∑ x∈V,x)
 · rw[if_neg (not_not.mpr hu),za0]
   split_ifs with hW
   · have ⟨hWE,hWc,hWs⟩:=ccs hW;refine clc fun u hu' =>mf.mpr ⟨(msd.mp hu').1,?_⟩
     have:=z42 hA haA n hWE hWc hWs hu';rwa [hVc,show k - 1+1=k by omega] at this
   · exact Nat.zero_le _
 · rw[if_pos hu]
   have r:V.filter (fun u=>¬ vh A a k (2*b+ ∑ x∈V.erase u,x))=V:=
    filter_true_of_mem fun u huV ⟨m,hm,ha1,hz⟩=>hu
     ⟨vC m u,by have:=wF hm ((es _ _).trans (es _ _) (n huV));exact this,
      by unfold vC;split_ifs <;> omega,
      by rw[wH ((es _ _).trans (es _ _) (n huV)),hz];have hs:=as2 V id huV;dsimp[id] at hs;linear_combination hs⟩
   have t:¬ ∃ W⊆(A.erase b).erase a,#W=#V∧2*b+ ∑ x∈V,x=2*a+ ∑ x∈W,x:=by
    rintro ⟨W,hWE,hWc,hWs⟩
    have ⟨hw,h2a,hws⟩:=vJ haA (hWE.trans ((es _ _).trans (es _ _)))
    rw[hWc,hVc,show k - 1+2=k+1 by omega] at hw
    exact hu ⟨vv a W,hw,by linarith [h2a],hws.trans hWs.symm⟩
   rw[dif_neg t,az0,r,hVc]
private noncomputable def v3 {M:ℕ} (A:Finset (ZMod M)) (m j:ℤ):Finset (ZMod M×ZMod M):=
 A.offDiag.filter fun p=>mT A p.1 p.2=m∧pJ A p.1 p.2=j
private noncomputable def v9 {M:ℕ} (A:Finset (ZMod M)) (p:ZMod M×ZMod M) (t r:ℕ):ℚ:=
 ∑ row∈(hX A p.1 p.2).filter (fun row=>#row.1=r∧eT p.1 p.2 row=t),
  (1:ℚ) / (4:ℚ)^r
lemma wj {M:ℕ} {A:Finset (ZMod M)} {p:ZMod M×ZMod M}
 {row:SRow (ZMod M)} :
 row∈hX A p.1 p.2↔row.swap∈hX A p.2 p.1:=by
 constructor
 · intro hr;have ⟨hfe,hge2⟩:=mf.mp hr;have ⟨hpr,hdis,hne,hlen,hsum⟩:=mf.mp hfe;have ⟨h1,h2⟩:=mem_product.mp hpr
   have a:row.2.Nonempty:=qcp.mp (by rw[← hlen];exact qcp.mpr hne)
   exact mf.mpr ⟨mf.mpr ⟨mem_product.mpr ⟨h2,h1⟩,
    hdis.symm,a,hlen.symm,hsum.symm⟩,by change 2≤#row.2;rw[← hlen];exact hge2⟩
 · intro hr;have ⟨hfe,hge2⟩:=mf.mp hr;have ⟨hpr,hdis,hne,hlen,hsum⟩:=mf.mp hfe;have ⟨h1,h2⟩:=mem_product.mp hpr;dsimp[Prod.swap] at h1 h2 hdis hne hlen hsum hge2
   have a:row.1.Nonempty:=qcp.mp (by rw[← hlen];exact qcp.mpr hne)
   exact mf.mpr ⟨mf.mpr ⟨mem_product.mpr ⟨h2,h1⟩,
    hdis.symm,a,hlen.symm,hsum.symm⟩,by change 2≤#row.1;rw[← hlen];exact hge2⟩
lemma wV {M:ℕ} [DecidableEq (ZMod M)] (p:ZMod M×ZMod M) (row:SRow (ZMod M)) :
 eT p.2 p.1 row.swap=eT p.1 p.2 row:=by
 unfold eT;dsimp[Prod.swap];omega
lemma z74 {M:ℕ} {A:Finset (ZMod M)} (p:ZMod M×ZMod M) :
 ∑ row∈hX A p.swap.1 p.swap.2,(1:ℚ) / (4:ℚ)^#row.1=
 ∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1:=by
 refine (sum_bij (fun row _ => row.swap)
  (fun row hrow=>(wj (p:=p)).mp hrow)
  (fun _ _ _ _ h=>Prod.swap_injective h)
  (fun row hrow=>⟨row.swap,(wj (p:=p.swap)).mp hrow,Prod.swap_swap row⟩)
  (fun row hrow=>by
   have hl:=(mf.mp (mf.mp hrow).1).2.2.2.1;change (1:ℚ) / (4:ℚ)^#row.1=(1:ℚ) / (4:ℚ)^#row.2;rw[hl])).symm
lemma z75 {M:ℕ} (A:Finset (ZMod M)) (p:ZMod M×ZMod M) (t r:ℕ) :
 v9 A p.swap t r=v9 A p t r:=by
 unfold v9;refine sum_bij (fun row _ => row.swap)
  (fun row hrow=>by
   have ⟨hh,hcard,ht⟩:=mf.mp hrow;have a:=wj.mp hh;have hl:=(mf.mp (mf.mp hh).1).2.2.2.1
   refine mf.mpr ⟨by simpa using a,?_,?_⟩
   · change #row.2=r;rw[← hl];exact hcard
   · rw[show eT p.1 p.2 row.swap=eT p.2 p.1 row by
      simpa using wV p.swap row];exact ht)
  (fun _ _ _ _ h=>Prod.swap_injective h)
  (fun row hrow=>by
   have ⟨hh,hcard,ht⟩:=mf.mp hrow;have a:=wj.mp hh;have hl:=(mf.mp (mf.mp hh).1).2.2.2.1;refine ⟨row.swap,mf.mpr ⟨a,?_,?_⟩,rfl⟩
   · change #row.2=r;rw[← hl];exact hcard
   · change eT p.2 p.1 row.swap=t;rw[wV];exact ht)
  (fun _ _ => rfl)
lemma wN {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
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
    · dsimp[Prod.swap];rw[w0 hA hinj hbA haA hba];exact hm
    · dsimp[Prod.swap];rw[wa];exact hpj)
   (fun _ _ _ _ h=>Prod.swap_injective h)
   (fun ⟨a,b⟩ hp=>by
    have ⟨hodd,hm,hpj,f⟩:=mf.mp hp;have ⟨haA,hbA,hab⟩:=mo.mp hodd
    have l:¬ (oA A b a).Nonempty:=fun h1=>by
     unfold pJ at hpj;rw[if_pos ⟨f,h1⟩] at hpj;omega
    refine ⟨(b,a),mf.mpr ⟨mf.mpr
     ⟨mo.mpr ⟨hbA,haA,hab.symm⟩,?_,?_⟩,l⟩,rfl⟩
    · rw[w0 hA hinj haA hbA hab];exact hm
    · rw[wa];exact hpj)
 rw[c,e,two_mul]
lemma z77 {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) {m j:ℤ} (hj:1≤ j) (t r:ℕ) :
 ∑ p∈v3 A m j,v9 A p t r=2* ∑ p∈oP A m j,v9 A p t r:=by
 let S1:=oP A m j
 let S2:=(v3 A m j).filter fun p=>¬ (oA A p.1 p.2).Nonempty
 have hpart: ∑ p∈v3 A m j,v9 A p t r=
  (∑ p∈S1,v9 A p t r)+ ∑ p∈S2,v9 A p t r:=by
  have c:S1=(v3 A m j).filter fun p=>(oA A p.1 p.2).Nonempty:=by
   ext p;simp[S1,oP,v3,and_assoc]
  rw[c];exact (sum_filter_add_sum_filter_not _ _ _).symm
 have hbij: ∑ p∈S2,v9 A p t r= ∑ p∈S1,v9 A p t r:=by
  refine sum_bij (fun p _ => p.swap)
   (fun ⟨b,a⟩ hp=>by
    have ⟨hpMJ,g⟩:=mf.mp hp;have ⟨hodd,hm,hpj⟩:=mf.mp hpMJ;have ⟨hbA,haA,hba⟩:=mo.mp hodd
    have d:(oA A a b).Nonempty:=by
     by_contra hno
     have e:oA A b a=∅:=nne2.mp g;have f:oA A a b=∅:=nne2.mp hno;unfold pJ at hpj;simp[e,f] at hpj;omega
    refine mf.mpr ⟨mo.mpr ⟨haA,hbA,hba.symm⟩,?_,?_,d⟩
    · dsimp[Prod.swap];rw[w0 hA hinj hbA haA hba];exact hm
    · dsimp[Prod.swap];rw[wa];exact hpj)
   (fun _ _ _ _ h=>Prod.swap_injective h)
   (fun ⟨a,b⟩ hp=>by
    have ⟨hodd,hm,hpj,d⟩:=mf.mp hp;have ⟨haA,hbA,hab⟩:=mo.mp hodd
    have g:¬ (oA A b a).Nonempty:=fun h1=>by
     unfold pJ at hpj;rw[if_pos ⟨d,h1⟩] at hpj;omega
    refine ⟨(b,a),mf.mpr ⟨mf.mpr
     ⟨mo.mpr ⟨hbA,haA,hab.symm⟩,?_,?_⟩,g⟩,rfl⟩
    · rw[w0 hA hinj haA hbA hab];exact hm
    · rw[wa];exact hpj)
   (fun p _ => (z75 A p t r).symm)
 linarith
lemma wv {M:ℕ} {A:Finset (ZMod M)} {m j:ℤ} (hj:1≤ j)
 {p:ZMod M×ZMod M} (hp:p∈oP A m j) :
 #(oA A p.1 p.2)=j.toNat∧oA A p.2 p.1=∅:=by
 have ⟨_,_,hpj,hne1⟩:=mf.mp hp
 have a:¬ (oA A p.2 p.1).Nonempty:=fun h2=>by
  unfold pJ at hpj;rw[if_pos ⟨hne1,h2⟩] at hpj;omega
 have b:oA A p.2 p.1=∅:=nne2.mp a;unfold pJ at hpj;rw[if_neg (fun h=>a h.2),b,card_empty,Nat.cast_zero,az0] at hpj
 exact ⟨by omega,b⟩
lemma z79 {M:ℕ} (hM:0< M) {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 {j:ℕ} (hj2:2≤ j) (hHc:#(oA A b a)=j) :
 ∑ r∈(hX A b a).filter (fun r=>a∉r.2),(1:ℚ) / (4:ℚ)^#r.1≤
  1 / (2:ℚ)^(j+2):=by
 let H:=oA A b a
 let Fne:=(hX A b a).filter fun r=>a∉r.2
 have c:Fne⊆fE A b a:=(fsu _ _).trans (fsu _ _);have d:=(vc hA hinj hbA haA hba).2.1
 have e:∀ r∈Fne,r.1⊆A∧r.2⊆A∧Disjoint r.1 r.2:=fun r hr=>by
  have b_:=(vc hA hinj hbA haA hba).1 r (c hr);exact ⟨b_.1,b_.2.1,b_.2.2.1⟩
 have f:z3 Fne:=fun r1 h1 r2 h2 hne=>d r1 (c h1) r2 (c h2) hne;have hH:∀ r∈Fne,H⊆r.2:=fun r hr=>
  (vL hA hbA haA hba (c hr)).1.resolve_left (mf.mp hr).2
 have h:=za e f fun r hr=>
  dl.mpr fun x hx1 hxH=>dl.mp (e r hr).2.2 hx1 (hH r hr hxH)
 have k: ∑ r∈Fne,(1:ℚ) / (4:ℚ)^#r.1=
  (1 / (2:ℚ)^j)* ∑ g∈Fne.image (fun r=>(r.1,r.2\H)),z4 g:=by
  rw[sum_image h.1,mul_sum];refine sum_congr rfl fun r hr=>?_;have hl:=((vc hA hinj hbA haA hba).1 r (c hr)).2.2.2.2.1;have hc:=csa (hH r hr);rw[hHc] at hc;unfold z4;dsimp only
  have hp:(4:ℚ)^#r.1=(2:ℚ)^(2*#r.1):=by rw[show (4:ℚ)=2^2 by norm_num,← pow_mul]
  rw[hp,show 2*#r.1=j+(#r.1+#(r.2\H)) by omega,pow_add];field_simp
 rw[k];have hperm:=ze hM sds hA hinj h.2.1 h.2.2
 have l: ∑ g∈Fne.image (fun r=>(r.1,r.2\H)),z4 g≤1 / 4:=by
  calc _≤ ∑ g∈Fne.image (fun r=>(r.1,r.2\H)),(1 / 4:ℚ)*z5 g:=
        sum_le_sum fun g hg=>by
          rw[z7];rcases mi.mp hg with ⟨r,hr,rfl⟩;have hl:=((vc hA hinj hbA haA hba).1 r (c hr)).2.2.2.2.1;have hc:=csa (hH r hr);rw[hHc] at hc
          have hbr:=zc hj2 (by omega:j≤#r.1)
          have hrc:0≤ z5 (r.1,r.2\H):=by unfold z5;positivity
          dsimp only;rw[show #(r.2\H)=#r.1 - j by omega];nlinarith
    _ = (1 / 4:ℚ)* ∑ g∈Fne.image (fun r=>(r.1,r.2\H)),z5 g:=(mul_sum _ _ _).symm
    _≤1 / 4:=by linarith
 calc (1 / (2:ℚ)^j)* ∑ g∈Fne.image (fun r=>(r.1,r.2\H)),z4 g
     ≤(1 / (2:ℚ)^j)*(1 / 4):=mul_le_mul_of_nonneg_left l (by positivity)
   _ = 1 / (2:ℚ)^(j+2):=by rw[pow_add];norm_num;ring
lemma wm {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 {b a:ZMod M} (hbA:b∈A) (haA:a∈A) (hba:b≠ a)
 {row:SRow (ZMod M)} (hr:row∈hX A b a)
 (hm:mT A b a=-1∨mT A b a=0) :
 v2 #A (mT A b a) (pJ A b a) (eT b a row) #row.1=true:=by
 have ⟨hfe,hge2⟩:=mf.mp hr;have ⟨hpr,hdis,_,hlen,hsum⟩:=mf.mp hfe;have c:=mpw.mp (mem_product.mp hpr).1;have d:=mpw.mp (mem_product.mp hpr).2;have ⟨hb_nQ,ha_nP⟩:=vF hA hbA haA hba hfe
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
  have ⟨hE1a,hE1b⟩:=vL hA hbA haA hba hfe;have q:oA A b a⊆row.2:=hE1a.resolve_left p;have s:oA A a b⊆row.1:=hE1b.resolve_left o;rcases hcases with hj2 | hrl | ⟨hm0,hj1⟩
  · unfold pJ at hj2
    split_ifs at hj2 with hboth
    · have:=(wt hA hbA haA hba hboth.1 hboth.2).2.2.2 row hfe
      rcases this with h | h <;> contradiction
    · omega
  · have hle:(pJ A b a).toNat≤ r:=by
     unfold pJ;split_ifs with hboth
     · simp
     · push Not at hboth
       by_cases h1:(oA A b a).Nonempty
       · have v:oA A a b=∅:=hboth h1;rw[v,card_empty,Nat.cast_zero,az0]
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
   have ⟨hc1,hc2⟩:=(vc hA hinj hbA haA hba).2.1 r0 hr0_f row hfe hf;rcases ce1.mp hr0_c with ⟨x0,hx0⟩;rcases ce1.mp (hd.symm.trans hr0_c) with ⟨y0,hy0⟩;rcases hc1 with ⟨z1,hz1⟩;rcases hc2 with ⟨z2,hz2⟩
   have hg:x0∈row.2:=by
    have:=mem_inter.mp hz1;rw[hx0,ms] at this;exact this.1 ▸ this.2
   have hh:y0∈row.1:=by
    have:=mem_inter.mp hz2;rw[hy0,ms] at this;exact this.2 ▸ this.1
   have hi:b∉r0.1:=by unfold eT at hc;split_ifs at hc <;> first | omega | assumption
   have hj:a∉r0.2:=by unfold eT at hc;split_ifs at hc <;> first | omega | assumption
   have ⟨h0a,h0b⟩:=vL hA hbA haA hba hr0_f;have hk:=h0a.resolve_left hj;have hl:=h0b.resolve_left hi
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
 unfold v2;by_cases hv:t=0
 · simp only[hv,beq_self_eq_true,Bool.true_and,qba,qbot,Bool.not_eq_true',
    Bool.eq_false_iff,beq_iff_eq,dq]
   refine ⟨⟨⟨⟨by rcases hm with h | h <;> simp[h],by omega⟩,hge2⟩,by simpa[hv] using f⟩,?_⟩;intro h;simp only[qbot,qba,beq_iff_eq,dq] at h;rcases h with (h | h) | ⟨hm0,hj1⟩
   · exact n ⟨hv,oL h⟩
   · exact n ⟨hv,oR (oL (by omega))⟩
   · exact n ⟨hv,oR (oR ⟨hm0,hj1⟩)⟩
 · simp only[show (t== 0)=false from beq_false_of_ne hv,Bool.false_and,Bool.not_false,
    bat,qba,qbot,beq_iff_eq,dq]
   exact ⟨⟨⟨by rcases hm with h | h <;> simp[h],e⟩,hge2⟩,f⟩
lemma wg {α:Type*} (L:List α) (f:α→ℚ) (init:ℚ) :
 L.foldl (fun acc x=>acc+f x) init=init+(L.map f).sum:=by
 induction L generalizing init with
 | nil=>simp
 | cons a tl ih=>simp only[lfc,qmc,qsc,ih];ring
lemma vV {α:Type*} (L:List α) (p:α→ Bool) (f:α→ℚ) (init:ℚ) :
 L.foldl (fun acc x=>if p x then acc+f x else acc) init=
  init+(L.map fun x=>if p x then f x else 0).sum:=by
 induction L generalizing init with
 | nil=>simp
 | cons a tl ih=>simp only[lfc,qmc,qsc,ih];split_ifs <;> ring
lemma z7d {M:ℕ} {A:Finset (ZMod M)} (hA:IsValidMod A)
 (hinj:Set.InjOn (fun x:ZMod M=>2*x) A) (t:ℕ) :
 vx A t 1=#(A.offDiag.filter fun p=>mT A p.1 p.2=(t:ℤ)):=by
 unfold vx;rw[card_eq_sum_ones,sum_filter];refine sum_congr rfl fun ⟨b,a⟩ hp=>?_;have ⟨hbA,haA,hba⟩:=mo.mp hp;have c:=(vc hA hinj hbA haA hba).2.2;have d:(fE A b a).filter (fun row=>#row.1=1∧eT b a row=t)=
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
lemma z7e {n k:ℕ} (hk1:1≤ k) (hkn:k≤ n - 1) :
 Nat.choose (n - 2) (n - k - 1)=Nat.choose (n - 2) (k - 1):=by
 have h:=Nat.choose_symm (n:=n - 2) (k:=k - 1) (by omega)
 rwa [show n - 2 - (k - 1)=n - k - 1 by omega] at h
lemma z7f {n s:ℕ} (hs2:2≤ s) (hsn:s≤ n) :
 Nat.choose (n - 1) (s - 2)*(n - (s - 1))=(n - 1)*Nat.choose (n - 2) (s - 2):=by
 have h:=Nat.add_one_mul_choose_eq (n - 2) (s - 2)
 have h':(n - 1)*Nat.choose (n - 2) (s - 2)=Nat.choose (n - 1) (s - 1)*(s - 1):=by
  rw[show n - 2+1=n - 1 by omega,show s - 2+1=s - 1 by omega] at h;exact h
 have h2:=Nat.choose_succ_right_eq (n - 1) (s - 2)
 rw[show s - 2+1=s - 1 by omega,show n - 1 - (s - 2)=n - (s - 1) by omega] at h2;linarith
lemma z80 {n k:ℕ} (hk2:2≤ k) (hkn:k≤ n - 1) :
 (k - 1)*Nat.choose (n - 2) (k - 1)=(n - k)*Nat.choose (n - 2) (k - 2):=by
 have h:=Nat.choose_succ_right_eq (n - 2) (k - 2)
 rw[show k - 2+1=k - 1 by omega,show n - 2 - (k - 2)=n - k by omega] at h;linarith
lemma wJ (L:List ℕ) (f g:ℕ→ℚ)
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
  x:=fun m j t r=>(∑ p∈v3 A m j,v9 A p t r) / (2*(d:ℚ))
  rho:=(M:ℚ) / (mN n:ℚ)
  U:=fun s=>(#(vb A s):ℚ) / (mN n:ℚ)
  Z:=fun s x y=>(zCount A s x y:ℚ) / (mN n:ℚ)
  v:=fun s x=>(vM A s x:ℚ) / ((n:ℚ)*(mN n:ℚ))
  q:=fun k=>(vj A k:ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ))}
set_option maxHeartbeats 1200000 in
lemma z82 {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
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
  (mV A hFix uWin).x m j t r=(∑ p∈oP A m j,v9 A p t r) / (medD #A:ℚ))
 (hsumF_eq_ori:∀ m j:ℤ,(m=-1∨m=0)→1≤ j→
  [0,1,2].foldl (fun acc t=>
   (List.range (#A / 2+1)).foldl (fun a r=>
    if v2 #A m j t r then a+(mV A hFix uWin).x m j t r else a) acc) 0=
  (∑ p∈oP A m j,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1) / (medD #A:ℚ))
 (hsumM2_eq:∀ m j:ℤ,(m=-1∨m=0)→
  (16:ℚ)*((if v2 #A m j 0 2 then (mV A hFix uWin).x m j 0 2 else 0)+
   (if v2 #A m j 1 2 then (mV A hFix uWin).x m j 1 2 else 0)+
   (if v2 #A m j 2 2 then (mV A hFix uWin).x m j 2 2 else 0))=
  (∑ p∈v3 A m j,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)) / (2*(medD #A:ℚ)))
 {tid:ℕ} (ht_lo:27≤ tid) (ht_hi:tid≤31) (a1 a2:ℤ)
 (hvr:vw (mV A hFix uWin).n (mV A hFix uWin).hFix (mV A hFix uWin).uWin (tid,a1,a2,0)=true) :
 let V:=mV A hFix uWin
 if vd tid then v5 V tid a1 a2=0 else v5 V tid a1 a2≤0:=by
 intro V
 set n:=#A
 set d:=medD n
 have b:0< d:=by
  have c:2≤ n*(n - 1):=calc 2≤6*1:=by decide
   _≤ n*(n - 1):=Nat.mul_le_mul hlo (by omega)
  exact Nat.div_pos c (by decide)
 have e:(0:ℚ)<(d:ℚ):=by exact_mod_cast b
 have g:0< M:=NeZero.pos M;have hVp':∀ m j:ℤ,1≤ j→ V.p m j=(#(oP A m j):ℚ) / (d:ℚ):=hVp_ori;have k:=@wJ;simp only[vw,qba,dq,beq_iff_eq] at hvr;rcases hvr with ⟨⟨_,hdom⟩,_⟩;have l:V.n=n:=rfl
 have o:tid=27∨tid=28∨tid=29∨tid=30∨tid=31:=by omega
 rcases o with rfl | rfl | rfl | rfl | rfl
 ·
  have q:1≤ a1:=(by simpa[qba,dq] using hdom:1≤ a1∧a1≤5).1
  rw[if_neg (by decide:¬ vd 27=true)];dsimp only[v5];simp only[l,w5];rw[vV,za0,hVp_ori (-1) a1 q];have s:∀ L:List ℕ,(L.map fun r=>if v2 n (-1) a1 0 r then V.x (-1) a1 0 r else 0).sum=
   (∑ p∈oP A (-1) a1,(L.map fun r=>if v2 n (-1) a1 0 r then v9 A p 0 r else 0).sum) / (d:ℚ):=fun L=>by
   induction L with | nil=>simp | cons r tl ih=>
    simp only[qmc,qsc,ih,sad];by_cases hv:v2 n (-1) a1 0 r=true
    · simp only[hv,itt];rw[hVx_ori (-1) a1 q 0 r];ring
    · simp[hv]
  rw[s];have u: ∑ p∈oP A (-1) a1,((List.range (n / 2+1)).map fun r=>if v2 n (-1) a1 0 r then v9 A p 0 r else 0).sum≤
   (if a1== 1 then (9 / 64:ℚ) else 1 / (2:ℚ)^(a1.toNat+2))*#(oP A (-1) a1):=by
   calc _≤ ∑ _p∈oP A (-1) a1,(if a1== 1 then (9 / 64:ℚ) else 1 / (2:ℚ)^(a1.toNat+2)):=sum_le_sum fun p hp=>by
         have ⟨hodd,hm,hpj,hj⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have v:=(wv q hp).1
         have w:=(wq g hA hinj hbA haA hba hm (by omega:1≤ a1.toNat) v).2.1
         have y:((List.range (n / 2+1)).map fun r=>if v2 n (-1) a1 0 r then v9 A p 0 r else 0).sum≤
             ∑ row∈(hX A p.1 p.2).filter (fun row=>eT p.1 p.2 row=0),(1:ℚ) / (4:ℚ)^#row.1:=by
           have h1:∀ r∈List.range (n / 2+1),
               (if v2 n (-1) a1 0 r then v9 A p 0 r else 0)≤
               ∑ row∈((hX A p.1 p.2).filter (fun row=>eT p.1 p.2 row=0)).filter (fun row=>#row.1=r),(1:ℚ) / (4:ℚ)^#row.1:=fun r _ => by
             split_ifs
             · unfold v9;refine le_of_eq (sum_congr (by ext row;simp only[mf];exact ⟨fun ⟨h1,h2,h3⟩=>⟨⟨h1,h3⟩,h2⟩,fun ⟨⟨h1,h3⟩,h2⟩=>⟨h1,h2,h3⟩⟩) fun row hrow=>by rw[(mf.mp hrow).2])
             · exact sum_nonneg fun _ _ => by positivity
           have z:((List.range (n / 2+1)).map fun r=>if v2 n (-1) a1 0 r then v9 A p 0 r else 0).sum≤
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
  rw[if_neg (by decide:¬ vd 28=true)];dsimp only[v5];simp only[l];rw[vV,za0,hVp_ori (-1) a1 q];have s:∀ L:List ℕ,
   (L.map fun r=>if v2 n (-1) a1 0 r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - a1) r:ℚ)*V.x (-1) a1 0 r else 0).sum=
   (∑ p∈oP A (-1) a1,(L.map fun r=>if v2 n (-1) a1 0 r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - a1) r:ℚ)*v9 A p 0 r else 0).sum) / (d:ℚ):=fun L=>by
   induction L with | nil=>simp | cons r tl ih=>
    simp only[qmc,qsc,ih,sad];by_cases hv:v2 n (-1) a1 0 r=true
    · simp only[hv,itt];rw[hVx_ori (-1) a1 q 0 r,mul_div_assoc',mul_sum];ring
    · simp[hv]
  rw[s];have u: ∑ p∈oP A (-1) a1,((List.range (n / 2+1)).map fun r=>
   if v2 n (-1) a1 0 r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - a1) r:ℚ)*v9 A p 0 r else 0).sum≤#(oP A (-1) a1):=by
   calc _≤ ∑ _p∈oP A (-1) a1,(1:ℚ):=sum_le_sum fun p hp=>by
         have ⟨hodd,hm,hpj,_⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have v:=(wv q hp).1
         have w:=(wq g hA hinj hbA haA hba hm (by omega:1≤ a1.toNat) v).1
         have h1:∀ r∈List.range (n / 2+1),
             (if v2 n (-1) a1 0 r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - a1) r:ℚ)*v9 A p 0 r else 0)≤
             ∑ row∈((hX A p.1 p.2).filter (fun row=>eT p.1 p.2 row=0)).filter (fun row=>#row.1=r),
               (1:ℚ) / (Nat.choose (2*#row.1 - a1.toNat) #row.1:ℚ):=fun r _ => by
           by_cases hv:v2 n (-1) a1 0 r=true
           · simp only[hv,itt];unfold v9;rw[mul_sum]
             refine le_of_eq (sum_congr (by ext row;simp only[mf];exact ⟨fun ⟨h1,h2,h3⟩=>⟨⟨h1,h3⟩,h2⟩,fun ⟨⟨h1,h3⟩,h2⟩=>⟨h1,h2,h3⟩⟩) fun row hrow=>?_);have hc:=(mf.mp hrow).2;rw[hc]
             have hno_bad:r≥ a1.toNat:=by simp[v2,qba] at hv;omega
             have hd:2*(r:ℤ) - a1=((2*r - a1.toNat:ℕ):ℤ):=by omega
             rw[hd];unfold iComb
             simp only[show ¬(((2*r - a1.toNat:ℕ):ℤ)<0) by omega,
               show ¬((r:ℤ)<0) by omega,show ¬((r:ℤ)>((2*r - a1.toNat:ℕ):ℤ)) by omega,
               Bool.or_self,bft,itf,decide_false,Int.toNat_natCast]
             have hp4:((2^(2*r):ℕ):ℚ)=(4:ℚ)^r:=by rw[show (4:ℚ)=2^2 by norm_num,← pow_mul];norm_cast
             rw[hp4];field_simp[pow_ne_zero r (by norm_num:(4:ℚ)≠0)]
           · simp only[hv,itf];exact sum_nonneg fun _ _ => div_nonneg (by norm_num) (Nat.cast_nonneg _)
         have z:((List.range (n / 2+1)).map fun r=>if v2 n (-1) a1 0 r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - a1) r:ℚ)*v9 A p 0 r else 0).sum≤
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
  rw[if_neg (by decide:¬ vd 29=true)];dsimp only[v5];simp only[l,w5]
  rw[hsumF_eq_ori (-1) a1 (oL rfl) (by omega),hVp_ori (-1) a1 (by omega)]
  have hlj:(if a1== 1 then (9 / 64:ℚ) else 1 / (2:ℚ)^(a1.toNat+2))=1 / (2:ℚ)^(a1.toNat+2):=by
   simp[show a1≠1 by omega]
  rw[hlj];have u: ∑ p∈oP A (-1) a1,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1≤
   (9 / 64+1 / (2:ℚ)^(a1.toNat+2))*#(oP A (-1) a1):=by
   calc _≤ ∑ _p∈oP A (-1) a1,(9 / 64+1 / (2:ℚ)^(a1.toNat+2)):=sum_le_sum fun p hp=>by
         have ⟨hodd,hm,_,_⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd
         have v:=(wv (by omega) hp).1
         have hi:=(wq g hA hinj hbA haA hba hm (by omega:1≤ a1.toNat) v).2.2.1
         have hj:=z79 g hA hinj hbA haA hba (by omega:2≤ a1.toNat) v
         rw[← sum_filter_add_sum_filter_not (hX A p.1 p.2) (fun row=>p.2∈row.2)];linarith
     _ = _:=by rw[sct,nsmul_eq_mul];ring
  have hb:=div_le_div_of_nonneg_right u e.le;rw[mul_div_assoc] at hb;linarith
 ·
  have hj3:3≤ a1:=(by simpa[qba,dq] using hdom:3≤ a1∧a1≤5).1
  rw[if_neg (by decide:¬ vd 30=true)];dsimp only[v5];simp only[l]
  rw[hVp_ori (-1) a1 (by omega)];have hk:(16:ℚ)*((if v2 n (-1) a1 0 2 then V.x (-1) a1 0 2 else 0)+
   (if v2 n (-1) a1 1 2 then V.x (-1) a1 1 2 else 0)+
   (if v2 n (-1) a1 2 2 then V.x (-1) a1 2 2 else 0))≤2*(#(oP A (-1) a1):ℚ) / (d:ℚ):=by
   have ht:∀ t:ℕ,(if v2 n (-1) a1 t 2 then V.x (-1) a1 t 2 else 0)=
    (∑ p∈oP A (-1) a1,if v2 n (-1) a1 t 2 then v9 A p t 2 else 0) / (d:ℚ):=fun t=>by
    by_cases hv:v2 n (-1) a1 t 2=true
    · simp only[hv,itt];exact hVx_ori (-1) a1 (by omega) t 2
    · simp[hv]
   rw[ht 0,ht 1,ht 2];simp_rw[← add_div,← sad,mul_div_assoc',mul_sum];refine div_le_div_of_nonneg_right ?_ e.le
   calc _≤ ∑ _p∈oP A (-1) a1,(2:ℚ):=sum_le_sum fun p hp=>by
         have ⟨hodd,hm,_,_⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd
         have v:=(wv (by omega) hp).1
         have hE7:=(wq g hA hinj hbA haA hba hm (by omega:1≤ a1.toNat) v).2.2.2
         have hv0:v2 n (-1) a1 0 2=false:=by simp[v2];omega
         simp only[hv0,bft,itf,za0];have hq:∀ t:ℕ,(1≤ t)→(16:ℚ)*(if v2 n (-1) a1 t 2 then v9 A p t 2 else 0)≤
             (#(((hX A p.1 p.2).filter (fun row=>p.2∈row.2)).filter fun row=>#row.1=2∧eT p.1 p.2 row=t):ℚ):=fun t ht1=>by
           split_ifs
           · unfold v9;rw[sct,nsmul_eq_mul]
             rw[show (16:ℚ)*((_:ℚ)*(1 / 4^2))=(_:ℚ) by ring]
             norm_cast;refine clc fun row hrow=>?_
             have ⟨hhi',hr2,htt⟩:=mf.mp hrow
             have haQ:p.2∈row.2:=by
               by_contra ha_nQ
               have hu:=(vL hA hbA haA hba (fsu _ _ hhi')).1.resolve_left ha_nQ;have hw:=(mf.mp (mf.mp hhi').1).2.2.2.1;have:=clc hu;omega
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
  rw[if_neg (by decide:¬ vd 31=true)];dsimp only[v5];simp only[l];have haa:∀ (ts:List Nat) (init:ℚ),
   ts.foldl (fun acc t=>(List.range (n / 2+1)).foldl (fun a r=>
    if v2 n (-1) a1 t r && (t== 2 || r< a1.toNat) then a+V.x (-1) a1 t r else a) acc) init=
   init+(ts.map fun t=>((List.range (n / 2+1)).map fun r=>
    if v2 n (-1) a1 t r && (t== 2 || r< a1.toNat) then V.x (-1) a1 t r else 0).sum).sum:=by
   intro ts;induction ts with
   | nil=>intro init;simp
   | cons t tl ih=>intro init;simp only[lfc,qmc,qsc];rw[vV,ih];ring
  rw[haa,za0,hVp_ori (-1) a1 (by omega)];have hab:∀ (ts:List Nat),
   (ts.map fun t=>((List.range (n / 2+1)).map fun r=>
    if v2 n (-1) a1 t r && (t== 2 || r< a1.toNat) then V.x (-1) a1 t r else 0).sum).sum=
   (∑ p∈oP A (-1) a1,(ts.map fun t=>((List.range (n / 2+1)).map fun r=>
    if v2 n (-1) a1 t r && (t== 2 || r< a1.toNat) then v9 A p t r else 0).sum).sum) / (d:ℚ):=by
   intro ts;induction ts with
   | nil=>simp
   | cons t tl ih=>
    simp only[qmc,qsc,ih,sad,add_div];congr 1;induction (List.range (n / 2+1)) with
    | nil=>simp
    | cons r rtl ihr=>
     simp only[qmc,qsc,ihr,sad,add_div];congr 1;by_cases hv':(v2 n (-1) a1 t r && (t== 2 || r< a1.toNat))=true
     · simp only[hv',itt];exact hVx_ori (-1) a1 (by omega) t r
     · simp only[hv',bft,itf,sum_const_zero,zero_div]
  rw[hab];have u: ∑ p∈oP A (-1) a1,(([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
   if v2 n (-1) a1 t r && (t== 2 || r< a1.toNat) then v9 A p t r else 0).sum).sum≤(9 / 64:ℚ)*#(oP A (-1) a1):=by
   calc _≤ ∑ _p∈oP A (-1) a1,(9 / 64:ℚ):=sum_le_sum fun p hp=>by
         have ⟨hodd,hm,_,_⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd
         have v:=(wv (by omega) hp).1
         have hi:=(wq g hA hinj hbA haA hba hm (by omega:1≤ a1.toNat) v).2.2.1
         let Fend:=(hX A p.1 p.2).filter fun row=>p.2∈row.2
         have hto:(([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
               if v2 n (-1) a1 t r && (t== 2 || r< a1.toNat) then v9 A p t r else 0).sum).sum≤
             ∑ row∈Fend,(1:ℚ) / (4:ℚ)^#row.1:=by
           have had:∀ t r:ℕ,
               (if v2 n (-1) a1 t r && (t== 2 || r< a1.toNat) then v9 A p t r else 0)≤
               ∑ row∈Fend.filter (fun row=>#row.1=r∧eT p.1 p.2 row=t),(1:ℚ) / (4:ℚ)^#row.1:=fun t r=>by
             split_ifs with hv
             · unfold v9;have hae:(hX A p.1 p.2).filter (fun row=>#row.1=r∧eT p.1 p.2 row=t)⊆
                   Fend.filter (fun row=>#row.1=r∧eT p.1 p.2 row=t):=fun row hrow=>by
                 have ⟨hhi',hc,o⟩:=mf.mp hrow;refine mf.mpr ⟨mf.mpr ⟨hhi',?_⟩,hc,o⟩;simp only[qba,qbot,beq_iff_eq,dq] at hv;rcases hv.2 with rfl | hw
                 · unfold eT at o;split_ifs at o <;> first | omega | assumption
                 · by_contra ha_nQ;have hu:=(vL hA hbA haA hba (fsu _ _ hhi')).1.resolve_left ha_nQ;have hw:=(mf.mp (mf.mp hhi').1).2.2.2.1;have:=clc hu;omega
               calc _ = ∑ row∈(hX A p.1 p.2).filter (fun row=>#row.1=r∧eT p.1 p.2 row=t),(1:ℚ) / (4:ℚ)^#row.1:=
                     sum_congr rfl fun row hrow=>by rw[(mf.mp hrow).2.1]
                 _≤ _:=sum_le_sum_of_subset_of_nonneg hae fun _ _ _ => by positivity
             · exact sum_nonneg fun _ _ => by positivity
           have haf:(([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
                 if v2 n (-1) a1 t r && (t== 2 || r< a1.toNat) then v9 A p t r else 0).sum).sum≤
               ∑ x∈(({0,1,2}:Finset ℕ)×ˢ Finset.range (n / 2+1)),
                 ∑ row∈Fend.filter (fun row=>#row.1=x.2∧eT p.1 p.2 row=x.1),(1:ℚ) / (4:ℚ)^#row.1:=by
             rw[sum_product]
             have hl:∀ f':ℕ→ℚ,∑ r∈Finset.range (n / 2+1),f' r=((List.range (n / 2+1)).map f').sum:=fun f' =>by
               rw[← List.sum_toFinset _ List.nodup_range];congr 1;ext r;simp
             simp only[sum_insert (by decide:(0:ℕ)∉({1,2}:Finset ℕ)),sum_insert (by decide:(1:ℕ)∉({2}:Finset ℕ)),ssn,qmc,qmn,qsc,qsn,az0,hl];have hli:∀ t:ℕ,((List.range (n / 2+1)).map fun r=>if v2 n (-1) a1 t r && (t== 2 || r< a1.toNat) then v9 A p t r else 0).sum≤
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
lemma z83 {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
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
  (mV A hFix uWin).x m j t r=(∑ p∈oP A m j,v9 A p t r) / (medD #A:ℚ))
 (hsumF_eq_ori:∀ m j:ℤ,(m=-1∨m=0)→1≤ j→
  [0,1,2].foldl (fun acc t=>
   (List.range (#A / 2+1)).foldl (fun a r=>
    if v2 #A m j t r then a+(mV A hFix uWin).x m j t r else a) acc) 0=
  (∑ p∈oP A m j,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1) / (medD #A:ℚ))
 (hsumM2_eq:∀ m j:ℤ,(m=-1∨m=0)→
  (16:ℚ)*((if v2 #A m j 0 2 then (mV A hFix uWin).x m j 0 2 else 0)+
   (if v2 #A m j 1 2 then (mV A hFix uWin).x m j 1 2 else 0)+
   (if v2 #A m j 2 2 then (mV A hFix uWin).x m j 2 2 else 0))=
  (∑ p∈v3 A m j,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)) / (2*(medD #A:ℚ)))
 {tid:ℕ} (ht_lo:32≤ tid) (ht_hi:tid≤35) (a1 a2:ℤ)
 (hvr:vw (mV A hFix uWin).n (mV A hFix uWin).hFix (mV A hFix uWin).uWin (tid,a1,a2,0)=true) :
 let V:=mV A hFix uWin
 if vd tid then v5 V tid a1 a2=0 else v5 V tid a1 a2≤0:=by
 intro V
 set n:=#A
 set d:=medD n
 have c:0< d:=by
  have e:2≤ n*(n - 1):=calc 2≤6*1:=by decide
   _≤ n*(n - 1):=Nat.mul_le_mul hlo (by omega)
  exact Nat.div_pos e (by decide)
 have f:(0:ℚ)<(d:ℚ):=by exact_mod_cast c
 have g:0< M:=NeZero.pos M;have k:∀ m j:ℤ,1≤ j→ V.p m j=(#(oP A m j):ℚ) / (d:ℚ):=hVp_ori;have l:=@wJ;simp only[vw,qba,dq,beq_iff_eq] at hvr;rcases hvr with ⟨⟨_,hdom⟩,_⟩;have o:V.n=n:=rfl
 have q:tid=32∨tid=33∨tid=34∨tid=35:=by omega
 rcases q with rfl | rfl | rfl | rfl
 ·
  rw[if_neg (by decide:¬ vd 32=true)];dsimp only[v5];simp only[o]
  rw[hsumM2_eq 0 1 (oR rfl),hVp_ori 0 1 (by omega),hVp_ori 1 1 (by omega)];have s:=z25 hA hinj;have u: ∑ p∈oP A 0 1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)≤
   #((oP A 0 1).filter fun p=>∃ r∈hX A p.1 p.2,#r.1=2):=by
   calc _≤ ∑ p∈oP A 0 1,(if ∃ r∈hX A p.1 p.2,#r.1=2 then (1:ℚ) else 0):=sum_le_sum fun p hp=>by
         by_cases he:∃ r∈hX A p.1 p.2,#r.1=2
         · rw[if_pos he];have ⟨hodd,hm0,hj1,_⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;exact_mod_cast (wp g hA hinj hbA haA hba hm0 (oR hj1)).1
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
      exact mf.mpr ⟨mo.mpr ⟨haA,hbA,hba.symm⟩,by dsimp only[Prod.swap];rw[w0 hA hinj hbA haA hba];exact hm',by dsimp only[Prod.swap];rw[wa];exact hpj,w⟩)
     (fun _ _ _ _ h=>Prod.swap_injective h)
     (fun ⟨a,b⟩ hp=>by
      have ⟨hodd,hm',hpj,w⟩:=mf.mp hp;have ⟨haA,hbA,hab⟩:=mo.mp hodd
      have y:¬ (oA A b a).Nonempty:=fun h1=>by unfold pJ at hpj;rw[if_pos ⟨w,h1⟩] at hpj;omega
      exact ⟨(b,a),mf.mpr ⟨mf.mpr ⟨mo.mpr ⟨hbA,haA,hab.symm⟩,by rw[w0 hA hinj haA hbA hab];exact hm',by rw[wa];exact hpj⟩,y⟩,rfl⟩)
     (fun p _ => by
      norm_cast;refine card_bij (fun row _ => row.swap)
       (fun row hr=>by have ⟨hh,hc⟩:=mf.mp hr;have hl:=(mf.mp (mf.mp hh).1).2.2.2.1;exact mf.mpr ⟨wj.mp hh,by dsimp[Prod.swap];rw[← hl];exact hc⟩)
       (fun _ _ _ _ h=>Prod.swap_injective h)
       (fun row hr=>by have ⟨hh,hc⟩:=mf.mp hr;have hl:=(mf.mp (mf.mp hh).1).2.2.2.1;exact ⟨row.swap,mf.mpr ⟨wj.mp hh,by dsimp[Prod.swap];rw[← hl];exact hc⟩,rfl⟩))
   linarith
  rw[h2];have z:(2* ∑ p∈oP A 0 1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)) / (2*(d:ℚ))*2 - (#(oP A 0 1):ℚ) / d - (#(oP A 1 1):ℚ) / d - 2 / d=
   (2* ∑ p∈oP A 0 1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ) - #(oP A 0 1) - #(oP A 1 1) - 2) / d:=by ring
  rw[z];exact div_nonpos_of_nonpos_of_nonneg (by linarith) f.le
 ·
  rw[if_neg (by decide:¬ vd 33=true)];dsimp only[v5];simp only[o];rw[k 1 2 (by omega)];have hVT:V.T=(tS A:ℚ) / (d:ℚ):=rfl;rw[hVT,sub_nonpos]
  have hb:(tS A:ℚ)≤(#(oP A 1 2):ℚ):=by exact_mod_cast hT_B2
  exact (div_le_div_iff_of_pos_right f).mpr (by convert hb)
 ·
  rw[if_neg (by decide:¬ vd 34=true)];dsimp only[v5];simp only[o];rw[k (-1) 4 (by omega),k 1 4 (by omega)]
  have hq:2*(tS A:ℚ)≤3*(#(oP A (-1) 4) - #(oP A 1 4)):=by
   have h:((2*tS A:ℕ):ℚ)≤((3*(#(oP A (-1) 4) - #(oP A 1 4)):ℕ):ℚ):=by exact_mod_cast h2T_V4
   push_cast[Nat.cast_sub hB4_V4] at h;exact h
  rw[show V.T=(tS A:ℚ) / (d:ℚ) by rfl]
  have:2*((tS A:ℚ) / d) - 3*((#(oP A (-1) 4):ℚ) / d)+3*((#(oP A 1 4):ℚ) / d)=
   (2*tS A - 3*(#(oP A (-1) 4) - #(oP A 1 4))) / d:=by ring
  rw[this];exact div_nonpos_of_nonpos_of_nonneg (by linarith) f.le
 ·
  have ⟨hj2,hj4⟩:2≤ a1∧a1≤4:=by simpa[qba,dq] using hdom
  rw[if_neg (by decide:¬ vd 35=true)];dsimp only[v5];simp only[o]
  rw[vV,za0,k (-1) a1 (by omega),k 1 a1 (by omega)];have hd:∀ L:List ℕ,(L.map fun r=>if v2 n (-1) a1 0 r then V.x (-1) a1 0 r else 0).sum=
   (∑ p∈oP A (-1) a1,(L.map fun r=>if v2 n (-1) a1 0 r then v9 A p 0 r else 0).sum) / (d:ℚ):=fun L=>by
   induction L with | nil=>simp | cons r tl ih=>
    simp only[qmc,qsc,ih,sad];by_cases hv:v2 n (-1) a1 0 r=true
    · simp only[hv,itt];rw[hVx_ori (-1) a1 (by omega) 0 r];ring
    · simp[hv]
  rw[hd];have u: ∑ p∈oP A (-1) a1,((List.range (n / 2+1)).map fun r=>if v2 n (-1) a1 0 r then v9 A p 0 r else 0).sum≤
   ∑ p∈oP A (-1) a1,∑ row∈(hX A p.1 p.2).filter (fun row=>eT p.1 p.2 row=0),(1:ℚ) / (4:ℚ)^#row.1:=
   sum_le_sum fun p hp=>by
    have h1:∀ r∈List.range (n / 2+1),(if v2 n (-1) a1 0 r then v9 A p 0 r else 0)≤
     ∑ row∈((hX A p.1 p.2).filter (fun row=>eT p.1 p.2 row=0)).filter (fun row=>#row.1=r),(1:ℚ) / (4:ℚ)^#row.1:=fun r _ => by
     split_ifs
     · unfold v9;refine le_of_eq (sum_congr (by ext row;simp only[mf];exact ⟨fun ⟨h1,h2,h3⟩=>⟨⟨h1,h3⟩,h2⟩,fun ⟨⟨h1,h3⟩,h2⟩=>⟨h1,h2,h3⟩⟩) fun row hrow=>by rw[(mf.mp hrow).2])
     · exact sum_nonneg fun _ _ => by positivity
    have hf:((List.range (n / 2+1)).map fun r=>if v2 n (-1) a1 0 r then v9 A p 0 r else 0).sum≤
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
lemma z84 {M:ℕ} [NeZero M] {A:Finset (ZMod M)}
 (hA:IsValidMod A) (hinj:Set.InjOn (fun x:ZMod M=>2*x) A)
 (hlo:6≤#A) (hFix uWin:ℕ)
 (hd_eq:2*medD #A=#A.offDiag)
 (hCh:hFix=#((univ:Finset (ZMod M)).filter fun c=>#(dom A c)=6)∨hFix=2)
 (hrExpr_eq:∀ t r:ℕ,t≤2→1≤ r→2*r+2 - t≤#A→
  vu (mV A hFix uWin) t r=(vx A t r:ℚ) / (2*(medD #A:ℚ)*(4:ℚ)^r))
 (hsumZ_eq:∀ (s:ℕ) (f:ℕ→ℕ→ℕ),
  (zL #A s).foldl (fun acc p=>acc+(f p.1 p.2:ℚ)*(mV A hFix uWin).Z s p.1 p.2) 0=
  (((zL #A s).map fun p=>f p.1 p.2*zCount A s p.1 p.2).sum:ℚ) / (mN #A:ℚ))
 (hi6_eq:vZ (mV A hFix uWin)=(6*(#((univ:Finset (ZMod M)).filter fun c=>#(dom A c)=6):ℚ)) / (medD #A:ℚ))
 {tid:ℕ} (ht_lo:36≤ tid) (ht_hi:tid≤48) (a1 a2:ℤ)
 (hvr:vw (mV A hFix uWin).n (mV A hFix uWin).hFix (mV A hFix uWin).uWin (tid,a1,a2,0)=true) :
 let V:=mV A hFix uWin
 if vd tid then v5 V tid a1 a2=0 else v5 V tid a1 a2≤0:=by
 intro V
 set n:=#A
 set d:=medD n
 let c6:=(univ:Finset (ZMod M)).filter fun c=>#(dom A c)=6
 have b:(0:ℚ)<(n:ℚ):=by exact_mod_cast (by omega:0< n)
 have e:0< d:=Nat.div_pos (Nat.le_trans (by decide:2≤6*5) (Nat.mul_le_mul hlo (by omega))) (by decide:0<2)
 have g:(0:ℚ)<(d:ℚ):=by exact_mod_cast e
 have j:(0:ℚ)<(mN n:ℚ):=by dsimp[mN];positivity
 simp only[vw,qba,dq,beq_iff_eq] at hvr;rcases hvr with ⟨⟨_,hdom⟩,_⟩;have l:V.n=n:=rfl
 have m:tid=36∨tid=37∨(tid=38∨tid=39∨tid=40)∨tid=41∨tid=42∨tid=43∨tid=44∨tid=45∨tid=46∨tid=47∨tid=48:=by omega
 rcases m with rfl | rfl | h3840 | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 ·
  have o:=by simpa[qba,dq] using hdom
  have u:a1.toNat≤ n:=by dsimp[vr,V,mV] at o;omega
  rw[if_neg (by decide:¬ vd 36=true)];dsimp only[v5];simp only[l];have w:=z3a hA u;change (#(vb A a1.toNat):ℚ) / (mN n:ℚ)+#(vb A (n - a1.toNat)) / (mN n:ℚ) - (M:ℚ) / (mN n:ℚ)+(Nat.choose n a1.toNat:ℚ) / (mN n:ℚ)≤0
  have hq:(#(vb A a1.toNat):ℚ)+#(vb A (n - a1.toNat))+Nat.choose n a1.toNat≤ M:=by exact_mod_cast w
  have:(#(vb A a1.toNat):ℚ) / (mN n:ℚ)+#(vb A (n - a1.toNat)) / (mN n:ℚ) - (M:ℚ) / (mN n:ℚ)+(Nat.choose n a1.toNat:ℚ) / (mN n:ℚ)=
   ((#(vb A a1.toNat):ℚ)+#(vb A (n - a1.toNat))+Nat.choose n a1.toNat - M) / (mN n:ℚ):=by ring
  rw[this];exact div_nonpos_of_nonpos_of_nonneg (by linarith) j.le
 ·
  rw[if_neg (by decide:¬ vd 37=true)];dsimp only[v5];simp only[l];have h:=hsumZ_eq a1.toNat (fun _ _ => 1);simp only[Nat.cast_one] at h
  rw[h];simp only[one_mul];exact sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast z62 A a1.toNat) j.le)
 ·
  have z:2≤ a1.toNat∧a1.toNat≤ vr n:=by
   rcases h3840 with rfl | rfl | rfl <;> (change (decide (vk n uWin≤ a1.toNat) && decide (a1.toNat≤ vr n))=true at hdom;rw[qba,dq,dq] at hdom;dsimp only[vk,vr] at hdom ⊢;exact ⟨by omega,by omega⟩)
  have ha:2≤ a1.toNat:=z.1
  have hb:a1.toNat≤ n:=by dsimp[vr] at z;omega
  have he:∀ idx:ℕ,idx≤2→
   (zL n a1.toNat).foldl (fun acc p=>acc+
    ((if idx=0 then p.1*(p.1 - 1) / 2 else if idx=1 then p.1*p.2 else p.2*(p.2 - 1) / 2:ℕ):ℚ)*V.Z a1.toNat p.1 p.2) 0 -
   ([0,1,2].foldl (fun acc t=>(List.range (n / 2+1)).foldl (fun a r=>
    if 1≤ r && 2*r+2 - t≤ n then a+((vO n t r idx a1.toNat:ℚ) / (mN n:ℚ))*vu V t r else a) acc) 0)=0:=by
   intro idx hidx;have hL2:=z67 hA hinj ha hb idx hidx;have hi:(zL n a1.toNat).foldl (fun acc p=>acc+
    ((if idx=0 then p.1*(p.1 - 1) / 2 else if idx=1 then p.1*p.2 else p.2*(p.2 - 1) / 2:ℕ):ℚ)*V.Z a1.toNat p.1 p.2) 0=
    (((zL n a1.toNat).map fun p=>(if idx=0 then p.1*(p.1 - 1) / 2 else if idx=1 then p.1*p.2 else p.2*(p.2 - 1) / 2)*zCount A a1.toNat p.1 p.2).sum:ℚ) / (mN n:ℚ):=
    hsumZ_eq a1.toNat (fun x y=>if idx=0 then x*(x - 1) / 2 else if idx=1 then x*y else y*(y - 1) / 2)
   have hj:([0,1,2].foldl (fun acc t=>(List.range (n / 2+1)).foldl (fun a r=>
    if 1≤ r && 2*r+2 - t≤ n then a+((vO n t r idx a1.toNat:ℚ) / (mN n:ℚ))*vu V t r else a) acc) 0)=
    ((([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
     if 1≤ r∧2*r+2 - t≤ n then
      vx A t r*iComb (2 - (t:ℤ)) ((idx:ℤ) - (t:ℤ))*
      iComb ((n:ℤ) - 2 - 2*(r:ℤ)+(t:ℤ)) ((a1.toNat - 2:ℤ) - (r:ℤ) - (idx:ℤ)+(t:ℤ))
     else 0).sum).sum:ℚ) / (2*(mN n:ℚ)):=by
    have hf:∀ (ts:List Nat) (init:ℚ),
     ts.foldl (fun acc t=>(List.range (n / 2+1)).foldl (fun a r=>
      if 1≤ r && 2*r+2 - t≤ n then a+((vO n t r idx a1.toNat:ℚ) / (mN n:ℚ))*vu V t r else a) acc) init=
     init+(ts.map fun t=>((List.range (n / 2+1)).map fun r=>
      if 1≤ r && 2*r+2 - t≤ n then ((vO n t r idx a1.toNat:ℚ) / (mN n:ℚ))*vu V t r else 0).sum).sum:=by
     intro ts;induction ts with | nil=>intro init;simp | cons t tl ih=>intro init;simp only[lfc,qmc,qsc];rw[vV,ih];ring
    rw[hf,za0];have hk:∀ t∈([0,1,2]:List Nat),
     ((List.range (n / 2+1)).map fun r=>if 1≤ r && 2*r+2 - t≤ n then ((vO n t r idx a1.toNat:ℚ) / (mN n:ℚ))*vu V t r else 0).sum=
     (((List.range (n / 2+1)).map fun r=>if 1≤ r∧2*r+2 - t≤ n then
      vx A t r*iComb (2 - (t:ℤ)) ((idx:ℤ) - (t:ℤ))*
      iComb ((n:ℤ) - 2 - 2*(r:ℤ)+(t:ℤ)) ((a1.toNat - 2:ℤ) - (r:ℤ) - (idx:ℤ)+(t:ℤ)) else 0).sum:ℚ) / (2*(mN n:ℚ)):=fun t ht=>by
     have ht2:t≤2:=by simp at ht;omega
     induction (List.range (n / 2+1)) with
     | nil=>simp
     | cons r rtl ihr=>
      simp only[qba,dq] at ihr;simp only[qmc,qsc,qba,dq,nca];rw[ihr];by_cases hc:1≤ r∧2*r+2 - t≤ n
      · rw[if_pos hc,if_pos hc,hrExpr_eq t r ht2 hc.1 hc.2];unfold vO
        have hn:(2:ℚ)^(2*r)=(4:ℚ)^r:=by rw[show (4:ℚ)=2^2 by norm_num,← pow_mul]
        rw[show (medD n:ℚ)=(d:ℚ) from rfl,add_div];push_cast;rw[hn]
        congr 1;field_simp[g.ne',j.ne',pow_ne_zero r (by norm_num:(4:ℚ)≠0)]
        rw[show ((a1.toNat - 2:ℕ):ℤ) - ↑r - ↑idx+↑t=↑a1.toNat - 2 - ↑r - ↑idx+↑t by omega,show (medD n:ℚ)=(d:ℚ) from rfl];ring
      · rw[if_neg hc,if_neg hc,za0,Nat.cast_zero,za0]
    have ho:∀ (L:List Nat),(∀ t∈L,t∈([0,1,2]:List Nat))→
     (L.map fun t=>((List.range (n / 2+1)).map fun r=>if 1≤ r && 2*r+2 - t≤ n then ((vO n t r idx a1.toNat:ℚ) / (mN n:ℚ))*vu V t r else 0).sum).sum=
     ((L.map fun t=>((List.range (n / 2+1)).map fun r=>if 1≤ r∧2*r+2 - t≤ n then
      vx A t r*iComb (2 - (t:ℤ)) ((idx:ℤ) - (t:ℤ))*
      iComb ((n:ℤ) - 2 - 2*(r:ℤ)+(t:ℤ)) ((a1.toNat - 2:ℤ) - (r:ℤ) - (idx:ℤ)+(t:ℤ)) else 0).sum).sum:ℚ) / (2*(mN n:ℚ)):=fun L hL=>by
     induction L with | nil=>simp | cons t tl ih=>
      simp only[qmc,qsc,hk t (hL t (by simp)),ih (fun t' ht' =>hL t' (by simp[ht'])),nca];ring
    exact ho [0,1,2] fun _ h=>h
   have hq:(2*((zL n a1.toNat).map fun p=>(if idx=0 then p.1*(p.1 - 1) / 2 else if idx=1 then p.1*p.2 else p.2*(p.2 - 1) / 2)*zCount A a1.toNat p.1 p.2).sum:ℚ)=
    ((([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
     if 1≤ r∧2*r+2 - t≤ n then
      vx A t r*iComb (2 - (t:ℤ)) ((idx:ℤ) - (t:ℤ))*
      iComb ((n:ℤ) - 2 - 2*(r:ℤ)+(t:ℤ)) ((a1.toNat - 2:ℤ) - (r:ℤ) - (idx:ℤ)+(t:ℤ))
     else 0).sum).sum:ℚ):=by exact_mod_cast hL2
   rw[hi,hj];rw[← hq];ring
  rcases h3840 with rfl | rfl | rfl
  · rw[if_pos (by decide:vd 38=true)];dsimp only[v5];simp only[l];simpa using he 0 (by omega)
  · rw[if_pos (by decide:vd 39=true)];dsimp only[v5];simp only[l];simpa using he 1 (by omega)
  · rw[if_pos (by decide:vd 40=true)];dsimp only[v5];simp only[l];simpa using he 2 (by omega)
 ·
  have o:=by simpa[qba,dq] using hdom
  have ha:2≤ a1.toNat:=by dsimp[vk,V,mV] at o;omega
  have hb:a1.toNat≤ n:=by dsimp[vr,V,mV] at o;omega
  rw[if_pos (by decide:vd 41=true)];dsimp only[v5];simp only[l];have h:=hsumZ_eq a1.toNat (fun x _ => x);have hp:=(wX hA hinj ha hb).1;rw[h,show ((zL n a1.toNat).map fun p=>p.1*zCount A a1.toNat p.1 p.2).sum=n*Nat.choose (n - 1) (a1.toNat - 2) from hp];push_cast;ring
 ·
  have o:=by simpa[qba,dq] using hdom
  have ha:2≤ a1.toNat:=by dsimp[vk,V,mV] at o;omega
  have hb:a1.toNat≤ n:=by dsimp[vr,V,mV] at o;omega
  rw[if_pos (by decide:vd 42=true)];dsimp only[v5];simp only[l];have h:=hsumZ_eq a1.toNat (fun _ y=>y);have hp:=(wX hA hinj ha hb).2;rw[h,show ((zL n a1.toNat).map fun p=>p.2*zCount A a1.toNat p.1 p.2).sum=(if 1≤ a1.toNat - 2 then n*Nat.choose (n - 1) (a1.toNat - 3) else 0) from hp];by_cases hh:1≤ a1.toNat - 2
  · simp only[hh,itt];rw[show a1.toNat - 2 - 1=a1.toNat - 3 by omega];push_cast;ring
  · simp only[hh,itf];norm_num
 ·
  have o:=by simpa[qba,dq] using hdom
  have ha:2≤ a1.toNat:=by dsimp[vk,V,mV] at o;omega
  have hb:a1.toNat≤ n:=by dsimp[vr,V,mV] at o;omega
  rw[if_neg (by decide:¬ vd 43=true)];dsimp only[v5];simp only[l];have hL3:=wZ hA hinj ha hb;rw[wg,za0]
  have hl:∀ L:List ℕ,(L.map fun x=>(1:ℚ)*V.v a1.toNat x).sum=((L.map fun x=>vM A a1.toNat x).sum:ℚ) / ((n:ℚ)*(mN n:ℚ)):=fun L=>by
   induction L with | nil=>simp | cons x tl ih=>simp only[qmc,qsc,ih,nca];dsimp[V,mV];ring
  rw[hl];have hq:(((xV n a1.toNat).map fun x=>vM A a1.toNat x).sum:ℚ)+(n:ℚ)*Nat.choose (n - 1) (a1.toNat - 2)+(n:ℚ)*#(vb A (a1.toNat - 1))≤
   (n:ℚ)*#(vb A a1.toNat):=by exact_mod_cast hL3
  have:-V.U a1.toNat+V.U (a1.toNat - 1)+((xV n a1.toNat).map fun x=>vM A a1.toNat x).sum / ((n:ℚ)*(mN n:ℚ))+(Nat.choose (n - 1) (a1.toNat - 2):ℚ) / (mN n:ℚ)=
   ((((xV n a1.toNat).map fun x=>vM A a1.toNat x).sum:ℚ)+(n:ℚ)*Nat.choose (n - 1) (a1.toNat - 2)+(n:ℚ)*#(vb A (a1.toNat - 1)) - (n:ℚ)*#(vb A a1.toNat)) / ((n:ℚ)*(mN n:ℚ)):=by dsimp[V,mV];rw[show (#A:ℚ)=(n:ℚ) from rfl,show (mN #A:ℚ)=(mN n:ℚ) from rfl];field_simp[b.ne',j.ne'];ring
  rw[this];exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
 ·
  have o:=by simpa[qba,dq] using hdom
  have ha:2≤ a1.toNat:=by dsimp[vk,V,mV] at o;omega
  have hb:a1.toNat≤ n:=by dsimp[vr,V,mV] at o;omega
  rw[if_pos (by decide:vd 44=true)];dsimp only[v5];simp only[l];have hL4:=z6b hA hinj ha hb;rw[wg,za0]
  have hl:∀ L:List ℕ,(L.map fun x=>((n*x:ℕ):ℚ)*V.v a1.toNat x).sum=((L.map fun x=>x*vM A a1.toNat x).sum:ℚ) / (mN n:ℚ):=fun L=>by
   induction L with | nil=>simp | cons x tl ih=>simp only[qmc,qsc,nca];rw[ih];push_cast;dsimp[V,mV];rw[show (#A:ℚ)=(n:ℚ) from rfl,show (mN #A:ℚ)=(mN n:ℚ) from rfl];field_simp[b.ne',j.ne']
  rw[hl,← hL4];have hu:((n*Nat.choose (n - 1) (a1.toNat - 2)*(n - (a1.toNat - 1)):ℕ):ℚ)=
   (n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (a1.toNat - 1 - 1):ℚ):=by
   have:=z7f ha hb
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
  have hy:1≤ a1.toNat:=by dsimp[vk,V,mV] at hx;omega
  have hz:a1.toNat≤ n - 1:=by dsimp[vk,V,mV] at hx;omega
  set k:=a1.toNat
  rw[if_neg (by decide:¬ vd 45=true)];dsimp only[v5];simp only[l,bft,itf];have hL5:=z6e hA hy hz;have hce:=(wM hA hinj hy hz).1
  have hac:0< Nat.choose (n - 2) (k - 1):=Nat.choose_pos (by omega)
  have had:(0:ℚ)<(n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ):=by
   have:0< n - 1:=by omega
   positivity
  rw[vV,za0];have hae:((List.range (n / 2+1)).map fun r=>if 1≤ r && 2*r+2≤ n then vT n k r 1*vu V 0 r else 0).sum=
   (((List.range (n / 2+1)).map fun r=>if 1≤ r∧2*r+2≤ n then vx A 0 r*iComb ((n:ℤ) - 2 - 2*(r:ℤ)) ((k:ℤ) - 1 - (r:ℤ)) else 0).sum:ℚ) /
   ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)):=by
   induction (List.range (n / 2+1)) with | nil=>simp | cons r tl ih=>
    simp only[qba,dq] at ih;simp only[qmc,qsc,qba,dq,nca];rw[ih];by_cases hc:1≤ r∧2*r+2≤ n
    · rw[if_pos hc,if_pos hc]
      rw[hrExpr_eq 0 r (by omega) hc.1 (by omega)];unfold vT
      simp only[show (Nat.choose (n - 2) (k - 1)== 0)=false by simp[Nat.ne_of_gt hac],bft,itf]
      have hd2:2*(d:ℚ)=(n:ℚ)*((n - 1:ℕ):ℚ):=by
       have:2*d=n*(n - 1):=by rw[hd_eq,offDiag_card,Nat.mul_sub_one]
       exact_mod_cast this
      have hn:(2:ℚ)^(2*r)=(4:ℚ)^r:=by rw[show (4:ℚ)=2^2 by norm_num,← pow_mul]
      rw[hd2];push_cast;rw[hn];field_simp[g.ne',b.ne',had.ne']
    · rw[if_neg hc,if_neg hc];simp
  rw[hae];have hsym:Nat.choose (n - 2) (n - k - 1)=Nat.choose (n - 2) (k - 1):=z7e hy hz
  set E5:ℚ:=(((List.range (n / 2+1)).map fun r=>if 1≤ r∧2*r+2≤ n then vx A 0 r*iComb ((n:ℤ) - 2 - 2*(r:ℤ)) ((k:ℤ) - 1 - (r:ℤ)) else 0).sum:ℚ)
  have hL5':n*(n - 1)*Nat.choose (n - 2) (k - 1)≤ vj A k+vj A (n - k)+
   ((List.range (n / 2+1)).map fun r=>if 1≤ r∧2*r+2≤ n then vx A 0 r*iComb ((n:ℤ) - 2 - 2*(r:ℤ)) ((k:ℤ) - 1 - (r:ℤ)) else 0).sum:=by
   dsimp only at hL5;rw[hce] at hL5;have hai:∀ r:ℕ,Int.subNatNat n 2 - (2*r:ℕ)=(n:ℤ) - 2 - 2*(r:ℤ)∧Int.subNatNat (k - 1) r=(k:ℤ) - 1 - (r:ℤ):=
    fun r=>⟨by simp[Int.subNatNat_eq_coe],by simp[Int.subNatNat_eq_coe];omega⟩
   simpa only[hai,Nat.cast_mul,nco] using hL5
  have hq:(n:ℚ)*((n - 1:ℕ):ℚ)*Nat.choose (n - 2) (k - 1)≤(vj A k:ℚ)+vj A (n - k)+E5:=by
   simpa only[nca,Nat.cast_mul] using (Nat.cast_le (α:=ℚ)).mpr hL5'
  have hqn:V.q (n - k)=(vj A (n - k):ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)):=by
   dsimp[V,mV];rw[hsym]
  rw[hqn];dsimp[V,mV];rw[show (#A:ℚ)=(n:ℚ) from rfl,show ((#A - 1:ℕ):ℚ)=((n - 1:ℕ):ℚ) from rfl,
   show (Nat.choose (#A - 2) (k - 1):ℚ)=(Nat.choose (n - 2) (k - 1):ℚ) from rfl]
  have hn1:((n - 1:ℕ):ℚ)≠0:=by exact_mod_cast (by omega:n - 1≠0)
  have hrw:-(vj A k:ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)) -
   (vj A (n - k):ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)) -
   E5 / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ))+1=
   ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ) - (vj A k:ℚ) - vj A (n - k) - E5) /
   ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)):=by field_simp[had.ne',hn1];ring
  rw[show -((vj A k:ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)))=-(vj A k:ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)) by ring]
  rw[hrw];exact div_nonpos_of_nonpos_of_nonneg (by linarith) had.le
 ·
  have hx:=by simpa[qba,dq] using hdom
  have hk2:2≤ a1.toNat:=by dsimp[vk,V,mV] at hx;omega
  have hz:a1.toNat≤ n - 1:=by dsimp[vk,V,mV] at hx;omega
  set k:=a1.toNat
  rw[if_neg (by decide:¬ vd 46=true)];dsimp only[v5];simp only[l,itt];have hL6:=z6f hA hk2 hz
  have hce:=(wM hA hinj (by omega:1≤ k) hz).2
  have hac:0< Nat.choose (n - 2) (k - 1):=Nat.choose_pos (by omega)
  have had:(0:ℚ)<(n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ):=by
   have:0< n - 1:=by omega
   positivity
  rw[vV,za0];have hae:((List.range (n / 2+1)).map fun r=>if 1≤ r && 2*r+2≤ n then vT n k r r*vu V 0 r else 0).sum=
   (((List.range (n / 2+1)).map fun r=>if 1≤ r∧2*r+2≤ n then r*vx A 0 r*iComb ((n:ℤ) - 2 - 2*(r:ℤ)) ((k:ℤ) - 1 - (r:ℤ)) else 0).sum:ℚ) /
   ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)):=by
   induction (List.range (n / 2+1)) with | nil=>simp | cons r tl ih=>
    simp only[qba,dq] at ih;simp only[qmc,qsc,qba,dq,nca];rw[ih];by_cases hc:1≤ r∧2*r+2≤ n
    · rw[if_pos hc,if_pos hc]
      rw[hrExpr_eq 0 r (by omega) hc.1 (by omega)];unfold vT
      simp only[show (Nat.choose (n - 2) (k - 1)== 0)=false by simp[Nat.ne_of_gt hac],bft,itf]
      have hd2:2*(d:ℚ)=(n:ℚ)*((n - 1:ℕ):ℚ):=by
       have:2*d=n*(n - 1):=by rw[hd_eq,offDiag_card,Nat.mul_sub_one]
       exact_mod_cast this
      have hn:(2:ℚ)^(2*r)=(4:ℚ)^r:=by rw[show (4:ℚ)=2^2 by norm_num,← pow_mul]
      rw[hd2];push_cast;rw[hn];field_simp[g.ne',b.ne',had.ne']
    · rw[if_neg hc,if_neg hc];simp
  rw[hae]
  have hao:((k - 1:ℕ):ℚ)*V.q (k - 1)=((n - k:ℕ):ℚ)*(vj A (k - 1):ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)):=by
   have hc1:0< Nat.choose (n - 2) (k - 2):=Nat.choose_pos (by omega)
   have hst:=z80 hk2 hz
   dsimp[V,mV];rw[show k - 1 - 1=k - 2 by omega,show (#A:ℚ)=(n:ℚ) from rfl,show ((#A - 1:ℕ):ℚ)=((n - 1:ℕ):ℚ) from rfl,show Nat.choose (#A - 2) (k - 2)=Nat.choose (n - 2) (k - 2) from rfl]
   have hstQ:((k - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)=((n - k:ℕ):ℚ)*(Nat.choose (n - 2) (k - 2):ℚ):=by exact_mod_cast hst
   have hn1:((n - 1:ℕ):ℚ)≠0:=by exact_mod_cast (by omega:n - 1≠0)
   have has:(Nat.choose (n - 2) (k - 2):ℚ)≠0:=by exact_mod_cast hc1.ne'
   have hat:(Nat.choose (n - 2) (k - 1):ℚ)≠0:=by exact_mod_cast hac.ne'
   calc ((k - 1:ℕ):ℚ)*((vj A (k - 1):ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 2):ℚ)))
       =(vj A (k - 1):ℚ)*(((k - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 2):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)):=by field_simp[b.ne',hn1,has,hat]
     _ = (vj A (k - 1):ℚ)*(((n - k:ℕ):ℚ)*(Nat.choose (n - 2) (k - 2):ℚ)) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 2):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)):=by rw[hstQ]
     _ = ((n - k:ℕ):ℚ)*(vj A (k - 1):ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)):=by field_simp[b.ne',hn1,has,hat]
  set E6:ℚ:=(((List.range (n / 2+1)).map fun r=>if 1≤ r∧2*r+2≤ n then r*vx A 0 r*iComb ((n:ℤ) - 2 - 2*(r:ℤ)) ((k:ℤ) - 1 - (r:ℤ)) else 0).sum:ℚ)
  have hL6':(k - 1)*vj A k+
   ((List.range (n / 2+1)).map fun r=>if 1≤ r∧2*r+2≤ n then r*vx A 0 r*iComb ((n:ℤ) - 2 - 2*(r:ℤ)) ((k:ℤ) - 1 - (r:ℤ)) else 0).sum≤(n - k)*vj A (k - 1):=by
   dsimp only at hL6;rw[hce] at hL6;have hai:∀ r:ℕ,Int.subNatNat n 2 - (2*r:ℕ)=(n:ℤ) - 2 - 2*(r:ℤ)∧Int.subNatNat k 1 - (r:ℤ)=(k:ℤ) - 1 - (r:ℤ):=
    fun r=>⟨by simp[Int.subNatNat_eq_coe],by simp[Int.subNatNat_eq_coe]⟩
   simpa only[hai,Nat.cast_mul,nco] using hL6
  have hq:((k - 1:ℕ):ℚ)*(vj A k:ℚ)+E6≤((n - k:ℕ):ℚ)*(vj A (k - 1):ℚ):=by
   simpa only[nca,Nat.cast_mul] using (Nat.cast_le (α:=ℚ)).mpr hL6'
  rw[neg_mul,hao];dsimp[V,mV];rw[show (#A:ℚ)=(n:ℚ) from rfl,show ((#A - 1:ℕ):ℚ)=((n - 1:ℕ):ℚ) from rfl,
   show (Nat.choose (#A - 2) (k - 1):ℚ)=(Nat.choose (n - 2) (k - 1):ℚ) from rfl]
  change -(((n - k:ℕ):ℚ)*(vj A (k - 1):ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)))+
   ((k - 1:ℕ):ℚ)*((vj A k:ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)))+
   E6 / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ))≤0
  have hrw:-(((n - k:ℕ):ℚ)*(vj A (k - 1):ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)))+
   ((k - 1:ℕ):ℚ)*((vj A k:ℚ) / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)))+
   E6 / ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ))=
   (((k - 1:ℕ):ℚ)*(vj A k:ℚ)+E6 - ((n - k:ℕ):ℚ)*(vj A (k - 1):ℚ)) /
   ((n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)):=by ring
  rw[hrw];exact div_nonpos_of_nonpos_of_nonneg (by linarith) had.le
 ·
  rw[if_pos (by decide:vd 47=true)];dsimp only[v5];simp only[l];rw[show vZ V=(6*(#c6:ℚ)) / (d:ℚ) from hi6_eq,show V.H=(#c6:ℚ) from rfl]
  have hdne:(d:ℚ)≠0:=by have h2le:2≤ n*(n - 1):=Nat.le_trans (by decide:2≤6*5) (Nat.mul_le_mul hlo (by omega));exact_mod_cast (Nat.div_pos h2le (by decide:0<2):0< d).ne'
  field_simp[hdne];ring
 ·
  have hlt2:hFix<2:=by
   have hd':decide (#A≤14)=true∧decide (hFix<2)=true:=by convert (qba _ _).mp (by simpa only[V,mV] using hdom) using 2;all_goals first | rfl | exact congrArg (·=true) (by congr 1;apply Subsingleton.elim)
   exact dq.mp hd'.2
  rw[if_pos (by decide:vd 48=true)];dsimp only[v5];simp only[l]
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
  change (#(v3 A m j):ℚ) / (2*(d:ℚ))=_;rw[wN hA hinj hj];push_cast;field_simp[he.ne']
 have ho:∀ m j:ℤ,1≤ j→∀ t r:ℕ,
  V.x m j t r=(∑ p∈oP A m j,v9 A p t r) / (d:ℚ):=fun m j hj t r=>by
  change (∑ p∈v3 A m j,v9 A p t r) / (2*(d:ℚ))=_;rw[z77 hA hinj hj t r];field_simp[he.ne']
 have hu:∀ t r:ℕ,t≤2→1≤ r→2*r+2 - t≤ n→
  vu V t r=(vx A t r:ℚ) / (2*(d:ℚ)*(4:ℚ)^r):=fun t r ht2 hr1 hrt=>by
  unfold vu;by_cases h1:r=1
  · subst h1;simp only[beq_self_eq_true,itt];rw[wg,za0];have hy:((vo.filter (·.1== (t:ℤ))).map fun c=>V.p c.1 c.2).sum=
     (#(A.offDiag.filter fun p=>mT A p.1 p.2=(t:ℤ)):ℚ) / (2*(d:ℚ)):=by
     have hnd:(vo.filter (·.1== (t:ℤ))).Nodup:=
      (by decide:vo.Nodup).filter _
     have l:#(A.offDiag.filter fun p=>mT A p.1 p.2=(t:ℤ))=
      ((vo.filter (·.1== (t:ℤ))).map fun c=>#(v3 A c.1 c.2)).sum:=by
      rw[← List.sum_toFinset _ hnd];rw[← card_biUnion]
      · congr 1;ext ⟨b,a⟩;simp only[mf,mem_biUnion,List.mem_toFinset,List.mem_filter,beq_iff_eq,v3]
        constructor
        · rintro ⟨hodd,hm⟩;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have hcm:=pair_class_mem hA hinj hM hno4 hd6 hbA haA hba
          exact ⟨(mT A b a,pJ A b a),⟨by simpa[vo] using hcm,hm⟩,hodd,rfl,rfl⟩
        · rintro ⟨⟨m',j' ⟩,⟨_,rfl⟩,hodd,hm,_⟩;exact ⟨hodd,hm⟩
      · intro c1 _ c2 _ hne;refine dl.mpr fun p h1 h2=>hne ?_;have ⟨_,hm1,hj1⟩:=mf.mp h1;have ⟨_,hm2,hj2⟩:=mf.mp h2;exact Prod.ext (hm1.symm.trans hm2) (hj1.symm.trans hj2)
     have:∀ (L:List (ℤ×ℤ)),(L.map fun c=>(#(v3 A c.1 c.2):ℚ) / (2*(d:ℚ))).sum=
      ((L.map fun c=>#(v3 A c.1 c.2)).sum:ℚ) / (2*(d:ℚ)):=fun L=>by
      induction L with
      | nil=>simp
      | cons a tl ih=>simp only[qmc,qsc,ih,nca];ring
     rw[l];exact this _
    rw[hy,z7d hA hinj t];norm_num;ring
  · have hr2:2≤ r:=by omega
    simp only[show (r== 1)=false by simp[h1],bft,itf];rw[vV,za0]
    have hnd:vA.Nodup:=by decide
    have hord:vx A t r=
     (vA.map fun c=>if v2 n c.1 c.2 t r then
      ∑ p∈v3 A c.1 c.2,#((hX A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=t)
      else 0).sum:=by
     have hae:(vA.map fun c=>if v2 n c.1 c.2 t r then
      ∑ p∈v3 A c.1 c.2,#((hX A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=t)
      else 0).sum=
      (vA.map fun c=>
       ∑ p∈v3 A c.1 c.2,#((hX A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=t)).sum:=by
      congr 1;refine mcl fun c hc=>?_;by_cases hv:v2 n c.1 c.2 t r=true
      · simp[hv]
      · rw[if_neg hv]
        have haf:(∑ p∈v3 A c.1 c.2,#((hX A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=t))=0:=
         sum_eq_zero fun p hp=>by
          rw[cez,filter_eq_empty_iff];intro row hrow ⟨hr_eq,ht_eq⟩;have ⟨hodd,hm_eq,hj_eq⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd
          have hag:mT A p.1 p.2=-1∨mT A p.1 p.2=0:=by
           rw[hm_eq];simp only[vA,List.mem_cons,List.not_mem_nil,or_false] at hc;rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          have hv':=wm hA hinj hbA haA hba hrow hag;rw[hm_eq,hj_eq,ht_eq,hr_eq] at hv';exact hv hv'
        exact_mod_cast haf.symm
     rw[hae,← List.sum_toFinset _ hnd];unfold vx;have hai:(vA.toFinset:Set (ℤ×ℤ)).PairwiseDisjoint (fun c=>v3 A c.1 c.2):=fun c1 _ c2 _ hne=>
      dl.mpr fun p h1 h2=>hne (Prod.ext
       ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1)
       ((mf.mp h1).2.2.symm.trans (mf.mp h2).2.2))
     rw[← sum_biUnion hai]
     have haj:vA.toFinset.biUnion (fun c=>v3 A c.1 c.2)⊆A.offDiag:=fun p hp=>by
      rcases mem_biUnion.mp hp with ⟨_,_,hpm⟩;exact (mf.mp hpm).1
     rw[sum_subset haj]
     · refine sum_congr rfl fun p _ => ?_;congr 1;ext row;simp only[mf,hX]
       constructor
       · rintro ⟨hfe,hrc,htc⟩;exact ⟨⟨hfe,by omega⟩,hrc,htc⟩
       · rintro ⟨⟨hfe,_⟩,hrc,htc⟩;exact ⟨hfe,hrc,htc⟩
     · intro ⟨b,a⟩ hp hnot;have ⟨hbA,haA,hba⟩:=mo.mp hp;have hcm:=pair_class_mem hA hinj hM hno4 hd6 hbA haA hba
       have hak:mT A b a=1∨mT A b a=2:=by
        by_contra h12;push Not at h12
        have hal:(mT A b a,pJ A b a)∈vA:=by
         simp only[vo,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hcm;simp only[vA,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq];rcases hcm with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ |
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
       have ⟨hc1,hc2⟩:=(vc hA hinj hbA haA hba).2.1 r0 han row (mf.mp hrow).1 har;rcases ce1.mp hao with ⟨x0,hx0⟩;rcases ce1.mp (haq.symm.trans hao) with ⟨y0,hy0⟩;rcases hc1 with ⟨z1,hz1⟩;rcases hc2 with ⟨z2,hz2⟩
       have has:x0∈row.2:=by have:=mem_inter.mp hz1;rw[hx0,ms] at this;exact this.1 ▸ this.2
       have hat:y0∈row.1:=by have:=mem_inter.mp hz2;rw[hy0,ms] at this;exact this.2 ▸ this.1
       have ⟨hb_nQ,ha_nP⟩:=vF hA hbA haA hba (mf.mp hrow).1;unfold eT at hap;rw[hx0,hy0] at hap;by_cases hbx:b=x0
       · exact hb_nQ (hbx ▸ has)
       · by_cases hay:a=y0
         · exact ha_nP (hay ▸ hat)
         · simp[hbx,hay] at hap
    have hau:∀ c:ℤ×ℤ,V.x c.1 c.2 t r=
     ((∑ p∈v3 A c.1 c.2,#((hX A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=t):ℕ):ℚ) / (2*(d:ℚ)*(4:ℚ)^r):=fun c=>by
     change (∑ p∈v3 A c.1 c.2,v9 A p t r) / (2*(d:ℚ))=_;have hs:∀ p∈v3 A c.1 c.2,v9 A p t r=
      (#((hX A p.1 p.2).filter fun row=>#row.1=r∧eT p.1 p.2 row=t):ℚ) / (4:ℚ)^r:=fun p _ => by
      unfold v9;rw[sct,nsmul_eq_mul];ring
     rw[sum_congr rfl hs,← Finset.sum_div];push_cast;ring
    have hav:∀ L:List (ℤ×ℤ),
     (L.map fun c=>if v2 n c.1 c.2 t r then V.x c.1 c.2 t r else 0).sum=
     ((L.map fun c=>if v2 n c.1 c.2 t r then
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
    if v2 n m j t r then a+V.x m j t r else a) acc) 0=
  (∑ p∈v3 A m j,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1) / (2*(d:ℚ)):=fun m j hm=>by
  have haz:∀ (ts:List Nat) (init:ℚ),
   ts.foldl (fun acc t=>(List.range (n / 2+1)).foldl (fun a r=>if v2 n m j t r then a+V.x m j t r else a) acc) init=
   init+(ts.map fun t=>((List.range (n / 2+1)).map fun r=>if v2 n m j t r then V.x m j t r else 0).sum).sum:=by
   intro ts;induction ts with
   | nil=>intro init;simp
   | cons t tl ih=>intro init;simp only[lfc,qmc,qsc];rw[vV,ih];ring
  rw[haz,za0];have hbb:∀ p∈v3 A m j,
   ∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1=
   (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
    if v2 n m j t r then ∑ row∈(hX A p.1 p.2).filter (fun row=>#row.1=r∧eT p.1 p.2 row=t),(1:ℚ) / (4:ℚ)^r else 0).sum).sum:=fun p hp=>by
   have ⟨hodd,hm_e,hj_e⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd
   let f (t r:ℕ):ℚ:= ∑ row∈(hX A p.1 p.2).filter (fun row=>#row.1=r∧eT p.1 p.2 row=t),(1:ℚ) / (4:ℚ)^r
   have hbc:∀ t∈([0,1,2]:List Nat),∀ r∈List.range (n / 2+1),
    (if v2 n m j t r then f t r else 0)=f t r:=fun t _ r _ => by
    by_cases hv:v2 n m j t r=true;· simp[hv]
    · simp only[hv,itf];symm;refine sum_eq_zero fun row hrow=>?_;have ⟨hhi',hr',ht' ⟩:=mf.mp hrow;have hv':=wm hA hinj hbA haA hba hhi' (hm_e ▸ hm);rw[hm_e,hj_e,ht',hr'] at hv';exact absurd hv' hv
   have hbd:(([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>if v2 n m j t r then f t r else 0).sum).sum=
    (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>f t r).sum).sum:=by
    congr 1;refine mcl fun t ht=>by
     congr 1;exact mcl fun r hr=>hbc t ht r hr
   rw[hbd];have hbe:(([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>f t r).sum).sum=
    ∑ x∈(({0,1,2}:Finset ℕ)×ˢ (Finset.range (n / 2+1))),f x.1 x.2:=by
    rw[sum_product]
    have hl:∀ (g:ℕ→ℚ),∑ r∈Finset.range (n / 2+1),g r=((List.range (n / 2+1)).map g).sum:=fun g=>by
     rw[← List.sum_toFinset _ List.nodup_range];congr 1;ext r;simp
    simp only[sum_insert (by decide:(0:ℕ)∉({1,2}:Finset ℕ)),sum_insert (by decide:(1:ℕ)∉({2}:Finset ℕ)),ssn,qmc,qmn,qsc,qsn,az0,hl]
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
   · intro hhi';have hv':=wm hA hinj hbA haA hba hhi' (hm_e ▸ hm);simp only[v2,qba,dq] at hv'
     exact ⟨(eT p.1 p.2 row,#row.1),⟨by omega,by omega⟩,hhi',rfl,rfl⟩
  have hbf:∀ (L:List ℕ) (S:Finset (ZMod M×ZMod M)) (g:ℕ→ ZMod M×ZMod M→ℚ),
   (L.map fun x=> ∑ p∈S,g x p).sum= ∑ p∈S,(L.map fun x=>g x p).sum:=by
   intro L S g;induction L with
   | nil=>simp
   | cons a tl ih=>simp only[qmc,qsc,ih,← sad]
  change (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
   if v2 n m j t r then (∑ p∈v3 A m j,v9 A p t r) / (2*(d:ℚ)) else 0).sum).sum=_
  simp_rw[show ∀ t r,(if v2 n m j t r then (∑ p∈v3 A m j,v9 A p t r) / (2*(d:ℚ)) else 0)=
   (∑ p∈v3 A m j,if v2 n m j t r then v9 A p t r else 0) / (2*(d:ℚ)) by
    intro t r;split_ifs <;> simp]
  have hbg:∀ (L:List ℕ) (g:ℕ→ℚ) (c:ℚ),(L.map fun x=>g x / c).sum=(L.map g).sum / c:=by
   intro L g c;induction L with | nil=>simp | cons a tl ih=>simp only[qmc,qsc,ih];ring
  have hbh:∀ (t:ℕ),((List.range (n / 2+1)).map fun r=>(∑ p∈v3 A m j,if v2 n m j t r then v9 A p t r else 0) / (2*(d:ℚ))).sum=
   ((List.range (n / 2+1)).map fun r=> ∑ p∈v3 A m j,if v2 n m j t r then v9 A p t r else 0).sum / (2*(d:ℚ)):=
   fun _ => hbg _ _ _
  rw[show (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
   (∑ p∈v3 A m j,if v2 n m j t r then v9 A p t r else 0) / (2*(d:ℚ))).sum).sum=
   (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
    ∑ p∈v3 A m j,if v2 n m j t r then v9 A p t r else 0).sum / (2*(d:ℚ))).sum from
   congrArg List.sum (mcl fun t _ => hbh t)]
  rw[hbg];rw[show (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
   ∑ p∈v3 A m j,if v2 n m j t r then v9 A p t r else 0).sum).sum=
   (([0,1,2]:List Nat).map fun t=> ∑ p∈v3 A m j,
    ((List.range (n / 2+1)).map fun r=>if v2 n m j t r then v9 A p t r else 0).sum).sum from
   congrArg List.sum (mcl fun t _ => hbf (List.range (n / 2+1)) (v3 A m j) _)]
  rw[hbf [0,1,2] (v3 A m j) _];exact congrArg (· / (2*(d:ℚ))) (sum_congr rfl fun p hp=>(hbb p hp).symm)
 have hbi:∀ m j:ℤ,(m=-1∨m=0)→1≤ j→
  [0,1,2].foldl (fun acc t=>
   (List.range (n / 2+1)).foldl (fun a r=>
    if v2 n m j t r then a+V.x m j t r else a) acc) 0=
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
      · dsimp[Prod.swap];rw[w0 hA hinj hbA haA hba];exact hm'
      · dsimp[Prod.swap];rw[wa];exact hpj)
     (fun _ _ _ _ h=>Prod.swap_injective h)
     (fun ⟨a,b⟩ hp=>by
      have ⟨hodd,hm',hpj,hbk⟩:=mf.mp hp;have ⟨haA,hbA,hab⟩:=mo.mp hodd
      have hbl:¬ (oA A b a).Nonempty:=fun h1=>by
       unfold pJ at hpj;rw[if_pos ⟨hbk,h1⟩] at hpj;omega
      exact ⟨(b,a),mf.mpr ⟨mf.mpr ⟨mo.mpr ⟨hbA,haA,hab.symm⟩,
       by rw[w0 hA hinj haA hbA hab];exact hm',by rw[wa];exact hpj⟩,hbl⟩,rfl⟩)
     (fun p _ => (z74 p).symm)
   linarith
  rw[h2]
  have o:∀ (a b:ℚ),b≠0→2*a / (2*b)=a / b:=fun a b hb=>by field_simp[hb]
  exact o _ _ he.ne'
 have hbm:∀ m j:ℤ,(m=-1∨m=0)→∀ k:ℕ,2≤ k→
  ((4:ℚ)^k)*((if v2 n m j 0 k then V.x m j 0 k else 0)+
   (if v2 n m j 1 k then V.x m j 1 k else 0)+
   (if v2 n m j 2 k then V.x m j 2 k else 0))=
  (∑ p∈v3 A m j,(#((hX A p.1 p.2).filter fun row=>#row.1=k):ℚ)) / (2*(d:ℚ)):=fun m j hm k hk2=>by
  have hbb:∀ p∈v3 A m j,
   (#((hX A p.1 p.2).filter fun row=>#row.1=k):ℚ)=
   (4:ℚ)^k*((if v2 n m j 0 k then v9 A p 0 k else 0)+
    (if v2 n m j 1 k then v9 A p 1 k else 0)+
    (if v2 n m j 2 k then v9 A p 2 k else 0)):=fun p hp=>by
   have ⟨hodd,hm_e,hj_e⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have hau:∀ t:ℕ,(4:ℚ)^k*(if v2 n m j t k then v9 A p t k else 0)=
    (#((hX A p.1 p.2).filter fun row=>#row.1=k∧eT p.1 p.2 row=t):ℚ):=fun t=>by
    by_cases hv:v2 n m j t k=true
    · simp only[hv,itt];unfold v9;rw[sct,nsmul_eq_mul];field_simp[he.ne']
    · rw[if_neg hv,mul_zero];symm;norm_cast;rw[cez,filter_eq_empty_iff];intro row hrow ⟨hr',ht' ⟩;have hv':=wm hA hinj hbA haA hba hrow (hm_e ▸ hm);rw[hm_e,hj_e,ht',hr'] at hv';exact hv hv'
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
  rw[sum_congr rfl hbb,← mul_sum];have hs:∀ t:ℕ,(if v2 n m j t k then V.x m j t k else 0)=
   (∑ p∈v3 A m j,if v2 n m j t k then v9 A p t k else 0) / (2*(d:ℚ)):=fun t=>by
   by_cases hv:v2 n m j t k=true
   · simp only[hv,itt];rfl
   · simp only[hv,bft,itf,sum_const_zero,zero_div]
  rw[hs 0,hs 1,hs 2];simp_rw[sad];ring
 have hbp:∀ m j:ℤ,(m=-1∨m=0)→
  (16:ℚ)*((if v2 n m j 0 2 then V.x m j 0 2 else 0)+
   (if v2 n m j 1 2 then V.x m j 1 2 else 0)+
   (if v2 n m j 2 2 then V.x m j 2 2 else 0))=
  (∑ p∈v3 A m j,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)) / (2*(d:ℚ)):=fun m j hm=>by
  simpa only[show (4:ℚ)^2=16 by norm_num] using hbm m j hm 2 (by omega)
 have hbq:∀ m j:ℤ,(m=-1∨m=0)→
  (64:ℚ)*((if v2 n m j 0 3 then V.x m j 0 3 else 0)+
   (if v2 n m j 1 3 then V.x m j 1 3 else 0)+
   (if v2 n m j 2 3 then V.x m j 2 3 else 0))=
  (∑ p∈v3 A m j,(#((hX A p.1 p.2).filter fun row=>#row.1=3):ℚ)) / (2*(d:ℚ)):=fun m j hm=>by
  simpa only[show (4:ℚ)^3=64 by norm_num] using hbm m j hm 3 (by omega)
 have hbr:∀ s a b:ℕ,2≤ s→ s≤ n→0< a+b→
  (zL n s).foldl (fun acc p=>acc+(if a≤ p.1 && b≤ p.2 then 1 else 0)*V.Z s p.1 p.2) 0=
  (#((univ:Finset (ZMod M)).filter fun z=>a≤#(pL A s z)∧b≤#(tL A s z)):ℚ) / (mN n:ℚ):=by
  intro s a b hs2 hsn hpos_ab;rw[wg,za0];have l:#((univ:Finset (ZMod M)).filter fun z=>a≤#(pL A s z)∧b≤#(tL A s z))=
   ((zL n s).map fun p=>if a≤ p.1∧b≤ p.2 then zCount A s p.1 p.2 else 0).sum:=by
   rw[← List.sum_toFinset _ (wT n s)];have hbs:(univ:Finset (ZMod M)).filter (fun z=>a≤#(pL A s z)∧b≤#(tL A s z))=
    ((zL n s).toFinset.filter fun p=>a≤ p.1∧b≤ p.2).biUnion fun p=>
     (vb A s).filter fun z=>#(pL A s z)=p.1∧#(tL A s z)=p.2:=by
    ext z;simp only[mf,mem_univ,true_and,mem_biUnion,List.mem_toFinset]
    constructor
    · rintro ⟨ha,hb⟩
      have hzK:z∈vb A s:=by
       by_cases hpa:0<#(pL A s z)
       · rcases qcp.mp hpa with ⟨p,hp⟩
         have ⟨hpA,V,hVp,hz' ⟩:p∈A∧∃ V∈(A.erase p).powersetCard (s - 2),2*p+ ∑ x∈V,x=z:=by
          simpa only[pL,mf] using hp
         have ⟨hVsub,hVc⟩:=qmp.mp hVp;have ⟨hw,h2p,hws⟩:=vJ hpA (hVsub.trans (es _ _))
         rw[hVc,show s - 2+2=s by omega] at hw;exact mf.mpr ⟨mem_univ _,vv p V,hw,⟨p,hpA,h2p⟩,hws.trans hz' ⟩
       · rcases qcp.mp (by omega:0<#(tL A s z)) with ⟨p,hp⟩
         have ⟨hpA,V,hVp,_,hz' ⟩:p∈A∧∃ V∈A.powersetCard (s - 2),p∈V∧2*p+ ∑ x∈V,x=z:=by
          simpa only[tL,mf] using hp
         have ⟨hVsub,hVc⟩:=qmp.mp hVp;have ⟨hw,h2p,hws⟩:=vJ hpA hVsub
         rw[hVc,show s - 2+2=s by omega] at hw;exact mf.mpr ⟨mem_univ _,vv p V,hw,⟨p,hpA,h2p⟩,hws.trans hz' ⟩
      exact ⟨(#(pL A s z),#(tL A s z)),⟨wx hA hinj hs2 hsn (by omega),ha,hb⟩,hzK,rfl,rfl⟩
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
  rw[wg,za0];have hl:∀ L:List (ℕ×ℕ),
   (L.map fun p=>(f p.1 p.2:ℚ)*((zCount A s p.1 p.2:ℚ) / (mN n:ℚ))).sum=
   ((L.map fun p=>f p.1 p.2*zCount A s p.1 p.2).sum:ℚ) / (mN n:ℚ):=fun L=>by
   induction L with | nil=>simp | cons x tl ih=>simp only[qmc,qsc,ih,nca,Nat.cast_mul];ring
  exact hl _
 have hbv:wd V=(5*(#c5:ℚ)) / (d:ℚ):=by
  unfold wd;rw[hi (-1) 4 (by omega),hi 1 4 (by omega),hi 1 3 (by omega)];change _ - _+2*_+(tS A:ℚ) / (d:ℚ)=_
  have hq:(5*(#c5:ℚ))=(#(oP A (-1) 4):ℚ) - #(oP A 1 4)+2*#(oP A 1 3)+tS A:=by
   have h5:5*#c5=#(oP A (-1) 4) - #(oP A 1 4)+2*#(oP A 1 3)+tS A:=by
    simpa only[c5,nco] using h5c5
   have hB4:#(oP A 1 4)≤#(oP A (-1) 4):=by simpa only[nco] using hB4_V4
   have h:(5*#c5+#(oP A 1 4):ℕ)=#(oP A (-1) 4)+2*#(oP A 1 3)+tS A:=by omega
   have hq':((5*#c5+#(oP A 1 4):ℕ):ℚ)=((#(oP A (-1) 4)+2*#(oP A 1 3)+tS A:ℕ):ℚ):=by exact_mod_cast h
   push_cast at hq';linarith
  rw[hq];ring
 have hbz:vZ V=(6*(#c6:ℚ)) / (d:ℚ):=by
  unfold vZ;rw[hi (-1) 5 (by omega),hi 1 4 (by omega)]
  have hq:(6*(#c6:ℚ))=(#(oP A (-1) 5):ℚ)+2*#(oP A 1 4):=by exact_mod_cast h6c6
  rw[hq];ring
 have hca:wb V≤(4*(#c4:ℚ)) / (d:ℚ):=by
  unfold wb;rw[hi (-1) 3 (by omega),hi 1 3 (by omega),hi 1 2 (by omega)];change _ - _+2*_ - 2*((tS A:ℚ) / (d:ℚ))≤ _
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
    have hle2:2*#(oP A 1 2)=#(v3 A 1 2):=(wN hA hinj (by omega)).symm
    have hle3:#(v3 A 1 2)≤#A.offDiag:=clc (fsu _ _)
    have:tS A≤ d:=by rw[← e] at hle3;omega
    exact_mod_cast this
  · exact ⟨by dsimp[V,mV];exact Nat.cast_nonneg _,fun h14=>by dsimp[V,mV];exact_mod_cast hE12_14 h14⟩
  · intro m j t r;refine ⟨by dsimp[V,mV];exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) (by positivity),?_⟩
    dsimp[V,mV];rw[div_le_one (by positivity)]
    calc ∑ p∈v3 A m j,v9 A p t r
        ≤ ∑ p∈v3 A m j,(1:ℚ):=sum_le_sum fun p hp=>by
          have ⟨hodd,hm_e,_⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;by_cases hag:mT A p.1 p.2=-1∨mT A p.1 p.2=0
          · have hE3:=wW hh hA hinj hbA haA hba hag
            calc v9 A p t r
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
                simp only[vo,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hcm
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
                  have hcm:=pair_class_mem hA hinj hM hno4 hd6 hbA haA hba;simp only[vo,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hcm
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
              have ⟨hc1,hc2⟩:=(vc hA hinj hbA haA hba).2.1 r0 han row hfe har;rcases ce1.mp hao with ⟨x0,hx0⟩;rcases ce1.mp (haq.symm.trans hao) with ⟨y0,hy0⟩;rcases hc1 with ⟨z1,hz1⟩;rcases hc2 with ⟨z2,hz2⟩
              have has:x0∈row.2:=by have:=mem_inter.mp hz1;rw[hx0,ms] at this;exact this.1 ▸ this.2
              have hat:y0∈row.1:=by have:=mem_inter.mp hz2;rw[hy0,ms] at this;exact this.2 ▸ this.1
              have ⟨hb_nQ,ha_nP⟩:=vF hA hbA haA hba hfe;unfold eT at hap;rw[hx0,hy0] at hap;by_cases hbx:p.1=x0
              · exact hb_nQ (hbx ▸ has)
              · by_cases hay:p.2=y0
                · exact ha_nP (hay ▸ hat)
                · simp[hbx,hay] at hap
            unfold v9;rw[hcj,sum_empty];norm_num
      _ = (#(v3 A m j):ℚ):=by simp
      _≤(2*(d:ℚ)):=by
          have:=clc (fsu _ A.offDiag:v3 A m j⊆A.offDiag)
          rw[← e] at this;exact_mod_cast this
  · exact ⟨by dsimp[V,mV];positivity,by dsimp[V,mV,mN];exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_sub_one_of_lt hM) (by positivity)⟩
  · intro s;refine ⟨by dsimp[V,mV];positivity,?_⟩
    dsimp[V,mV,mN];rw[div_le_one (by positivity)]
    have h1:#(vb A s)≤ M:=by
     calc #(vb A s)≤#(univ:Finset (ZMod M)):=card_le_univ _
       _ = M:=by simp
    exact_mod_cast (by omega:#(vb A s)≤2^n)
  · intro s x y;dsimp[V,mV];positivity
  · intro s x;dsimp[V,mV];positivity
  · intro k;refine ⟨by dsimp[V,mV];exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)),?_⟩;dsimp[V,mV]
    have hck:(0:ℚ)≤(n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ):=by positivity
    by_cases hdw:(n:ℚ)*((n - 1:ℕ):ℚ)*(Nat.choose (n - 2) (k - 1):ℚ)=0
    · rw[hdw,div_zero];norm_num
    · rw[div_le_one (lt_of_le_of_ne hck (Ne.symm hdw))]
      have hle:vj A k≤#A.offDiag*Nat.choose (n - 2) (k - 1):=by
       unfold vj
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
    have hs2:2≤ s:=by dsimp only[vk,V,mV] at hsa;omega
    have hsn:s≤ n:=by dsimp only[vr,V,mV] at hsb;omega
    have hv:=z69 hA hinj hs2 hsn hx;have haz:(zL n s).foldl (fun acc p=>
     if p.1== x then acc+((n - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0):Nat):ℚ)*V.Z s p.1 p.2 else acc) 0=
     (((zL n s).map fun p=>if p.1=x then (n - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0))*zCount A s p.1 p.2 else 0).sum:ℚ) / (mN n:ℚ):=by
     rw[vV,za0];have hl:∀ L:List (ℕ×ℕ),
      (L.map fun p=>if p.1== x then ((n - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0):Nat):ℚ)*((zCount A s p.1 p.2:ℚ) / (mN n:ℚ)) else 0).sum=
      ((L.map fun p=>if p.1=x then (n - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0))*zCount A s p.1 p.2 else 0).sum:ℚ) / (mN n:ℚ):=fun L=>by
      induction L with | nil=>simp | cons a tl ih=>
       simp only[beq_iff_eq] at ih;simp only[qmc,qsc,beq_iff_eq];rw[ih];by_cases hax:a.1=x <;> simp only[hax,itt,itf] <;> push_cast <;> ring
     exact hl _
    rw[show V.n=n from rfl,haz]
    have hL:(n:ℚ)*V.v s x=(vM A s x:ℚ) / (mN n:ℚ):=by dsimp[V,mV];rw[show (#A:ℚ)=(n:ℚ) from rfl,show (mN #A:ℚ)=(mN n:ℚ) from rfl];field_simp[hf.ne',hg.ne']
    rw[hL];exact div_le_div_of_nonneg_right (by exact_mod_cast hv) hg.le
  · intro tid a1 a2 hvr
    have hcp:=hvr;simp only[vw,qba,dq,beq_iff_eq] at hvr;rcases hvr with ⟨⟨_,hdom⟩,_⟩;have hcq:V.n=n:=rfl;have hc56:5*#c5+6*#c6≤ n:=hE11_c56;have hcr:∀ (s a:ℕ),
     (zL n s).foldl (fun acc p=>acc+(if a≤ p.1 then (1:ℚ) else 0)*V.Z s p.1 p.2) 0=
     (zL n s).foldl (fun acc p=>acc+(if a≤ p.1 && 0≤ p.2 then (1:ℚ) else 0)*V.Z s p.1 p.2) 0:=fun s a=>by
     congr 1;funext acc p;simp
    have hlist_le:=@wJ
    match tid with
    | 0=>
     have h10:n=10:=by simpa only[hcq,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ vd 0=true)];dsimp only[v5];simp only[hcq]
     rw[hbr 5 3 1 (by omega) (by omega) (by omega)];have hle:=(hS95.1 h10).2.1;change (10:ℚ) / (mN n:ℚ)*(#c6:ℚ) - _≤0
     rw[sub_nonpos];rw[show (10:ℚ) / (mN n:ℚ)*(#c6:ℚ)=((10*#c6:ℕ):ℚ) / (mN n:ℚ) by push_cast;ring]
     exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hg.le
    | 1=>
     have h10:n=10:=by simpa only[hcq,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ vd 1=true)];dsimp only[v5];simp only[hcq]
     rw[hcr 5 4,hbr 5 4 0 (by omega) (by omega) (by omega)];have hle:=(hS95.1 h10).1;change (4:ℚ) / (mN n:ℚ)*(#c6:ℚ) - _≤0
     rw[sub_nonpos];rw[show (4:ℚ) / (mN n:ℚ)*(#c6:ℚ)=((4*#c6:ℕ):ℚ) / (mN n:ℚ) by push_cast;ring]
     exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hg.le
    | 2=>
     have h10:n=10:=by simpa only[hcq,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ vd 2=true)];dsimp only[v5];simp only[hcq]
     rw[hcr 6 4,hbr 6 4 0 (by omega) (by omega) (by omega)];have hle:=(hS95.1 h10).2.2;change (8:ℚ) / (mN n:ℚ)*(#c6:ℚ) - _≤0
     rw[sub_nonpos];rw[show (8:ℚ) / (mN n:ℚ)*(#c6:ℚ)=((8*#c6:ℕ):ℚ) / (mN n:ℚ) by push_cast;ring]
     exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hg.le
    | 3=>
     have h12:n=12:=by simpa only[hcq,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ vd 3=true)];dsimp only[v5];simp only[hcq]
     rw[hcr 6 4,hbr 6 4 0 (by omega) (by omega) (by omega),hi 1 4 (by omega)];have hle:=hS95.2 h12;change (36:ℚ) / (mN n:ℚ)*(#c6:ℚ) - (10*(d:ℚ)) / (mN n:ℚ)*((#(oP A 1 4):ℚ) / (d:ℚ)) - _≤0;have hrw:(36:ℚ) / (mN n:ℚ)*(#c6:ℚ) - (10*(d:ℚ)) / (mN n:ℚ)*((#(oP A 1 4):ℚ) / (d:ℚ))=
      ((36*#c6:ℕ):ℚ) / (mN n:ℚ) - ((10*#(oP A 1 4):ℕ):ℚ) / (mN n:ℚ):=by push_cast;field_simp[he.ne',hg.ne']
     rw[hrw,sub_nonpos,sub_le_iff_le_add,← add_div]
     exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hg.le
    | 4=>simp at hdom
    | 5=>
     have h13:n≤13:=by simpa only[hcq,dq] using hdom
     rw[if_neg (by decide:¬ vd 5=true)];dsimp only[v5];simp only[hcq,hbv,hbz]
     have hc:#c5+#c6≤ n / 5:=by omega
     have h1:((d:ℚ) / 5)*(5*(#c5:ℚ) / d)+((d:ℚ) / 6)*(6*(#c6:ℚ) / d)=(#c5:ℚ)+(#c6:ℚ):=by
      have hcv:=he.ne'
      calc ((d:ℚ) / 5)*(5*(#c5:ℚ) / d)+((d:ℚ) / 6)*(6*(#c6:ℚ) / d)
          =(#c5:ℚ)*((d:ℚ) / d)+(#c6:ℚ)*((d:ℚ) / d):=by ring
        _ = (#c5:ℚ)+(#c6:ℚ):=by rw[div_self hcv];ring
     rw[h1];exact sub_nonpos.mpr (by exact_mod_cast hc)
    | 6=>
     rw[if_neg (by decide:¬ vd 6=true)];dsimp only[v5];simp only[hcq,hbv]
     exact sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast (by omega:5*#c5≤5*(n / 5))) he.le)
    | 7=>
     rw[if_neg (by decide:¬ vd 7=true)];dsimp only[v5];simp only[hcq,hbz]
     exact sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast (by omega:6*#c6≤6*(n / 6))) he.le)
    | 8=>
     rw[if_neg (by decide:¬ vd 8=true)];dsimp only[v5];simp only[hcq]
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
     rw[if_neg (by decide:¬ vd 9=true)];dsimp only[v5];simp only[hcq,hi 1 4 (by omega)];change ((12 - n:ℕ):ℚ)*(#c6:ℚ) - (d:ℚ)*((#(oP A 1 4):ℚ) / (d:ℚ))≤0;rw[mul_div_cancel₀ _ he.ne',sub_nonpos];exact_mod_cast hE12_1012 h10 h12
    | 10=>
     have h10:n=10:=by simpa only[hcq,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ vd 10=true)];dsimp only[v5];simp only[hcq]
     have h1:(d:ℚ)*wb V≤4*(#c4:ℚ):=by
      have:=mul_le_mul_of_nonneg_left hca he.le;rwa [mul_div_cancel₀ _ he.ne'] at this
     have h2:(8:ℚ)*(#c6:ℚ)+4*(#c4:ℚ)≤8:=by exact_mod_cast hE12_10_4 h10
     change (8:ℚ)*(#c6:ℚ)+(d:ℚ)*wb V - 8≤0;linarith
    | 11=>
     have h10:n=10:=by simpa only[hcq,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ vd 11=true)];dsimp only[v5];simp only[hcq,hi (-1) 2 (by omega)];change (d:ℚ)*((#(oP A (-1) 2):ℚ) / (d:ℚ))+27*(#c6:ℚ) - 30≤0;rw[mul_div_cancel₀ _ he.ne']
     have:(#(oP A (-1) 2):ℚ)+27*(#c6:ℚ)≤30:=by exact_mod_cast hE12_10_V2 h10
     linarith
    | 12=>
     have h12:n≤12:=by simpa only[hcq,dq] using hdom
     rw[if_neg (by decide:¬ vd 12=true)];dsimp only[v5];simp only[hcq,hbv];change ((n / 5:ℕ):ℚ)*(#c6:ℚ)+((d:ℚ) / 5)*(5*(#c5:ℚ) / d) - ((n / 5:ℕ):ℚ)≤0
     rw[show ((d:ℚ) / 5)*(5*(#c5:ℚ) / d)=(#c5:ℚ)*((d:ℚ) / d) by ring,div_self he.ne',mul_one]
     have:((n / 5:ℕ):ℚ)*(#c6:ℚ)+(#c5:ℚ)≤((n / 5:ℕ):ℚ):=by exact_mod_cast hE12_12 h12
     linarith
    | 13=>
     have h14:n≤14:=by simpa only[hcq,dq] using hdom
     rw[if_neg (by decide:¬ vd 13=true)];dsimp only[v5];simp only[hcq]
     change (#c6:ℚ) - 1≤0;linarith [show (#c6:ℚ)≤1 by exact_mod_cast hE12_14 h14]
    | 14=>
     have h7:n≤7:=by simpa only[hcq,dq] using hdom
     rw[if_neg (by decide:¬ vd 14=true)];dsimp only[v5];simp only[hcq,hi (-1) 4 (by omega),hi 1 4 (by omega),hi 1 3 (by omega)];change 3*((#(oP A (-1) 4):ℚ) / d - #(oP A 1 4) / d) - 2*((tS A:ℚ) / d)+#(oP A 1 3) / d≤0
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
     rw[if_neg (by decide:¬ vd 15=true)];dsimp only[v5];simp only[hcq]
     have hcy:#c6=0:=by simpa only[c6] using hE12_9 h9
     change (#c6:ℚ)≤0;rw[hcy];norm_num
    | 16=>
     rw[if_pos (by decide:vd 16=true)];dsimp only[v5];simp only[hcq];change vo.foldl (fun acc c=>acc+V.p c.1 c.2) 0 - 1=0;rw[wg,za0]
     have hnd:vo.Nodup:=by decide
     have htot:#A.offDiag=(vo.map fun c=>#(v3 A c.1 c.2)).sum:=by
      rw[← List.sum_toFinset _ hnd,← card_biUnion]
      · congr 1;ext ⟨b,a⟩
        simp only[mem_biUnion,List.mem_toFinset,v3,mf];exact ⟨fun hodd=>⟨(mT A b a,pJ A b a),
         by have ⟨hbA,haA,hba⟩:=mo.mp hodd;simpa[vo] using pair_class_mem hA hinj hM hno4 hd6 hbA haA hba,
         hodd,rfl,rfl⟩,fun ⟨_,_,hodd,_⟩=>hodd⟩
      · intro c1 _ c2 _ hne;exact dl.mpr fun p h1 h2=>hne (Prod.ext
         ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1)
         ((mf.mp h1).2.2.symm.trans (mf.mp h2).2.2))
     have hl:∀ L:List (ℤ×ℤ),(L.map fun c=>V.p c.1 c.2).sum=((L.map fun c=>#(v3 A c.1 c.2)).sum:ℚ) / (2*(d:ℚ)):=fun L=>by
      induction L with | nil=>simp | cons a tl ih=>simp only[qmc,qsc,ih,nca];dsimp[V,mV];ring
     rw[hl,← htot,← e];push_cast;field_simp[he.ne'];ring
    | 17=>
     rw[if_pos (by decide:vd 17=true)];dsimp only[v5];simp only[hcq];change vo.foldl (fun acc c=>acc+(c.2.natAbs:ℚ)*V.p c.1 c.2) 0 - 2*(V.p 0 0+V.p 0 1)=0;rw[wg,za0];have hE2b:=z1f hA hinj
     have hnd:vo.Nodup:=by decide
     have hdb: ∑ p∈A.offDiag,(pJ A p.1 p.2).natAbs=
      (vo.map fun c=>c.2.natAbs*#(v3 A c.1 c.2)).sum:=by
      rw[← List.sum_toFinset _ hnd];have hai:(vo.toFinset:Set (ℤ×ℤ)).PairwiseDisjoint (fun c=>v3 A c.1 c.2):=fun c1 _ c2 _ hne=>
       dl.mpr fun p h1 h2=>hne (Prod.ext
        ((mf.mp h1).2.1.symm.trans (mf.mp h2).2.1)
        ((mf.mp h1).2.2.symm.trans (mf.mp h2).2.2))
      have hU:vo.toFinset.biUnion (fun c=>v3 A c.1 c.2)=A.offDiag:=by
       ext ⟨b,a⟩;simp only[mem_biUnion,List.mem_toFinset,v3,mf];exact ⟨fun ⟨_,_,h,_⟩=>h,fun hodd=>⟨(mT A b a,pJ A b a),
        by have ⟨hbA,haA,hba⟩:=mo.mp hodd;simpa[vo] using pair_class_mem hA hinj hM hno4 hd6 hbA haA hba,hodd,rfl,rfl⟩⟩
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
     rw[if_neg (by decide:¬ vd 18=true)];dsimp only[v5];simp only[hcq];have hE2c:=z1e hA hinj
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
      have hd':((a1== -1 || a1== 0) && vA.contains (a1,a2))=true:=hdom;simpa[qbot,beq_iff_eq] using (qba _ _ |>.mp hd').1
     rw[if_neg (by decide:¬ vd 19=true)];dsimp only[v5];simp only[hcq];have haz:∀ (ts:List Nat) (init:ℚ),
      ts.foldl (fun acc t=>(List.range (n / 2+1)).foldl (fun a r=>
       if v2 n a1 a2 t r then a+((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*(if a1== 0 then 1 else 0)) (r - (if a1== 0 then 1 else 0) - if t== 2 then 1 else 0):ℚ)*V.x a1 a2 t r else a) acc) init=
      init+(ts.map fun t=>((List.range (n / 2+1)).map fun r=>
       if v2 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*(if a1== 0 then 1 else 0)) (r - (if a1== 0 then 1 else 0) - if t== 2 then 1 else 0):ℚ)*V.x a1 a2 t r else 0).sum).sum:=by
      intro ts;induction ts with
      | nil=>intro init;simp
      | cons t tl ih=>intro init;simp only[lfc,qmc,qsc];rw[vV,ih];ring
     rw[haz,za0]
     set ηI:ℤ:=if a1== 0 then 1 else 0
     set ηN:ℕ:=if a1=0 then 1 else 0
     have hsum_le:(([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
      if v2 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*V.x a1 a2 t r else 0).sum).sum≤
      (∑ p∈v3 A a1 a2,(1:ℚ)) / (2*(d:ℚ)):=by
      have hbb:∀ p∈v3 A a1 a2,
       (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
        if v2 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*v9 A p t r else 0).sum).sum≤1:=fun p hp=>by
       have ⟨hodd,hm_e,hj_e⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have hE3:=wW hh hA hinj hbA haA hba (hm_e ▸ hag)
       let g (t r:ℕ):ℚ:= ∑ row∈(hX A p.1 p.2).filter (fun row=>#row.1=r∧eT p.1 p.2 row=t),
        (1:ℚ) / (Nat.choose (2*#row.1 - eT p.1 p.2 row - 2*ηN) (#row.1 - ηN - if eT p.1 p.2 row=2 then 1 else 0):ℚ)
       have hdg:∀ t∈([0,1,2]:List Nat),∀ r∈List.range (n / 2+1),
        (if v2 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*v9 A p t r else 0)=g t r:=fun t ht_m r _ => by
        have ht2:t≤2:=by simp at ht_m;omega
        by_cases hv:v2 n a1 a2 t r=true
        · simp only[hv,itt];unfold v9;dsimp only[g];rw[mul_sum];refine sum_congr rfl fun row hrow=>?_;have ⟨_,hrc,htc⟩:=mf.mp hrow;rw[hrc,htc]
          have hcf:2≤ r:=by simp[v2,qba,dq] at hv;omega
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
        · simp only[hv,itf];symm;dsimp only[g];refine sum_eq_zero fun row hrow=>?_;have ⟨hhi',hrc,htc⟩:=mf.mp hrow;have hv':=wm hA hinj hbA haA hba hhi' (hm_e ▸ hag);rw[hm_e,hj_e,htc,hrc] at hv';exact absurd hv' hv
       have hc:(([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
        if v2 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*v9 A p t r else 0).sum).sum=
        (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>g t r).sum).sum:=by
        congr 1;refine mcl fun t ht=>by congr 1;exact mcl fun r hr=>hdg t ht r hr
       rw[hc];have hto:(([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>g t r).sum).sum=
        ∑ x∈({0,1,2}:Finset ℕ)×ˢ Finset.range (n / 2+1),g x.1 x.2:=by
        rw[sum_product]
        have hl:∀ f':ℕ→ℚ,∑ r∈Finset.range (n / 2+1),f' r=((List.range (n / 2+1)).map f').sum:=fun f' =>by
         rw[← List.sum_toFinset _ List.nodup_range];congr 1;ext r;simp
        simp only[qmc,qmn,qsc,qsn,az0,hl];norm_num
       rw[hto];dsimp only[g];rw[← sum_biUnion]
       · have hdl:(({0,1,2}:Finset ℕ)×ˢ Finset.range (n / 2+1)).biUnion
          (fun x=>(hX A p.1 p.2).filter fun row=>#row.1=x.2∧eT p.1 p.2 row=x.1)=hX A p.1 p.2:=by
          ext row;simp only[mem_biUnion,mem_product,mn,ms,mem_range,mf]
          constructor
          · rintro ⟨_,_,h,_,_⟩;exact h
          · intro hhi';have hv':=wm hA hinj hbA haA hba hhi' (hm_e ▸ hag);simp only[v2,qba,dq] at hv'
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
       (if v2 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*V.x a1 a2 t r else 0)=
       (∑ p∈v3 A a1 a2,if v2 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*v9 A p t r else 0) / (2*(d:ℚ)):=fun t r=>by
       by_cases hv:v2 n a1 a2 t r=true
       · simp only[hv,itt];dsimp only[V,mV];rw[mul_div_assoc',mul_sum]
       · simp[hv]
      change (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
       if v2 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*V.x a1 a2 t r else 0).sum).sum≤ _
      have hdn:∀ t,((List.range (n / 2+1)).map fun r=>
       if v2 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*V.x a1 a2 t r else 0).sum=
       ((List.range (n / 2+1)).map fun r=>
        ∑ p∈v3 A a1 a2,if v2 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*v9 A p t r else 0).sum / (2*(d:ℚ)):=fun t=>by
       calc _ = ((List.range (n / 2+1)).map fun r=>(∑ p∈v3 A a1 a2,if v2 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*v9 A p t r else 0) / (2*(d:ℚ))).sum:=by
             congr 1;exact mcl fun r _ => hdm t r
         _ = _:=hbg _ _ _
      rw[show (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
       if v2 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*V.x a1 a2 t r else 0).sum).sum=
       (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
        ∑ p∈v3 A a1 a2,if v2 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*v9 A p t r else 0).sum / (2*(d:ℚ))).sum from
       congrArg List.sum (mcl fun t _ => hdn t),hbg [0,1,2] _ _]
      rw[show (([0,1,2]:List Nat).map fun t=>((List.range (n / 2+1)).map fun r=>
       ∑ p∈v3 A a1 a2,if v2 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*v9 A p t r else 0).sum).sum=
       (([0,1,2]:List Nat).map fun t=> ∑ p∈v3 A a1 a2,((List.range (n / 2+1)).map fun r=>
        if v2 n a1 a2 t r then ((2^(2*r):ℕ):ℚ) / (iComb (2*(r:ℤ) - t - 2*ηI) (r - ηI - if t== 2 then 1 else 0):ℚ)*v9 A p t r else 0).sum).sum from
       congrArg List.sum (mcl fun t _ => hbf _ _),hbf]
      exact div_le_div_of_nonneg_right (sum_le_sum hbb) (by positivity)
     have hVp_eq:(∑ _p∈v3 A a1 a2,(1:ℚ)) / (2*(d:ℚ))=V.p a1 a2:=by
      change _ = (#(v3 A a1 a2):ℚ) / (2*(d:ℚ));rw[sct,nsmul_eq_mul,mul_one]
     linarith
    | 20=>
     have hdo:a1=0∨a1=1:=by simpa[qbot,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ vd 20=true)];dsimp only[v5,medB];simp only[hcq];rw[haw 0 a1 (oR rfl),hbp 0 a1 (oR rfl)];have hle: ∑ p∈v3 A 0 a1,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1≤
      (1 / 12 - (67 / 256:ℚ) / 4)* ∑ p∈v3 A 0 a1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)+
      ((67 / 256:ℚ) / 4)*#(v3 A 0 a1):=by
      rw[mul_sum,show ((67 / 256:ℚ) / 4)*#(v3 A 0 a1)= ∑ _p∈v3 A 0 a1,(67 / 256:ℚ) / 4 by rw[sct,nsmul_eq_mul];ring,← sad]
      refine sum_le_sum fun p hp=>by
       have ⟨hodd,hm0,hj⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;linarith [(wp hh hA hinj hbA haA hba hm0 (hj ▸ hdo)).2.2.1]
     have hd2:(0:ℚ)<2*(d:ℚ):=by positivity
     have hdq:=div_le_div_of_nonneg_right hle hd2.le;change _ - (1 / 12 - (67 / 256:ℚ) / 4)*_ - ((67 / 256:ℚ) / 4)*((#(v3 A 0 a1):ℚ) / (2*(d:ℚ)))≤0;rw[add_div,mul_div_assoc,mul_div_assoc] at hdq;linarith
    | 21=>
     have hdo:a1=0∨a1=1:=by simpa[qbot,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ vd 21=true)];dsimp only[v5,medB,w4];simp only[hcq];rw[haw 0 a1 (oR rfl),hbp 0 a1 (oR rfl),hbq 0 a1 (oR rfl)];have hle: ∑ p∈v3 A 0 a1,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1+
      ((3 / 512:ℚ) / 4)* ∑ p∈v3 A 0 a1,(#((hX A p.1 p.2).filter fun row=>#row.1=3):ℚ)≤
      (1 / 12 - (67 / 256:ℚ) / 4)* ∑ p∈v3 A 0 a1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)+
      ((67 / 256+3 / 512:ℚ) / 4)*#(v3 A 0 a1):=by
      simp_rw[mul_sum,show ((67 / 256+3 / 512:ℚ) / 4)*#(v3 A 0 a1)= ∑ _p∈v3 A 0 a1,(67 / 256+3 / 512:ℚ) / 4 by rw[sct,nsmul_eq_mul];ring,← sad]
      refine sum_le_sum fun p hp=>by
       have ⟨hodd,hm0,hj⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;linarith [(wp hh hA hinj hbA haA hba hm0 (hj ▸ hdo)).2.2.2]
     have hdq:=div_le_div_of_nonneg_right hle (by positivity:(0:ℚ)≤2*d)
     change _+((3 / 512:ℚ) / 4)*_ - (1 / 12 - (67 / 256:ℚ) / 4)*_ - ((67 / 256+3 / 512:ℚ) / 4)*((#(v3 A 0 a1):ℚ) / (2*(d:ℚ)))≤0;rw[add_div,add_div,mul_div_assoc,mul_div_assoc,mul_div_assoc] at hdq;linarith
    | 22=>
     have hdo:a1=0∨a1=1:=by simpa[qbot,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ vd 22=true)];dsimp only[v5];simp only[hcq];rw[hbp 0 a1 (oR rfl)]
     have hle: ∑ p∈v3 A 0 a1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)≤#(v3 A 0 a1):=by
      calc _≤ ∑ _p∈v3 A 0 a1,(1:ℚ):=sum_le_sum fun p hp=>by
            have ⟨hodd,hm0,hj⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;exact_mod_cast (wp hh hA hinj hbA haA hba hm0 (hj ▸ hdo)).1
        _ = _:=by rw[sct,nsmul_eq_mul,mul_one]
     exact sub_nonpos.mpr (div_le_div_of_nonneg_right hle (by positivity))
    | 23=>
     have hdo:a1=0∨a1=1:=by simpa[qbot,beq_iff_eq] using hdom
     rw[if_neg (by decide:¬ vd 23=true)];dsimp only[v5];simp only[hcq];rw[hbq 0 a1 (oR rfl),hbp 0 a1 (oR rfl)];have hle: ∑ p∈v3 A 0 a1,(#((hX A p.1 p.2).filter fun row=>#row.1=3):ℚ)+
      2* ∑ p∈v3 A 0 a1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)≤
      ((3 - a1:ℤ):ℚ)*#(v3 A 0 a1):=by
      rw[mul_sum,show ((3 - a1:ℤ):ℚ)*#(v3 A 0 a1)= ∑ _p∈v3 A 0 a1,((3 - a1:ℤ):ℚ) by rw[sct,nsmul_eq_mul];ring,← sad]
      refine sum_le_sum fun p hp=>by
       have ⟨hodd,hm0,hj⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have h:=(wp hh hA hinj hbA haA hba hm0 (hj ▸ hdo)).2.1
       rw[hj] at h;have hq:((3 - a1.toNat:ℕ):ℚ)=((3 - a1:ℤ):ℚ):=by rcases hdo with rfl | rfl <;> norm_num
       rw[← hq];exact_mod_cast h
     have hdq:=div_le_div_of_nonneg_right hle (by positivity:(0:ℚ)≤2*d)
     change _+2*_ - ((3 - a1:ℤ):ℚ)*((#(v3 A 0 a1):ℚ) / (2*(d:ℚ)))≤0;rw[add_div,mul_div_assoc,mul_div_assoc] at hdq;linarith
    | 24=>
     rw[if_neg (by decide:¬ vd 24=true)];dsimp only[v5,medB];simp only[hcq];rw[haw (-1) a1 (oL rfl)];have hle: ∑ p∈v3 A (-1) a1,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1≤
      (67 / 256:ℚ)*#(v3 A (-1) a1):=by
      calc _≤ ∑ _p∈v3 A (-1) a1,(67 / 256:ℚ):=sum_le_sum fun p hp=>by
            have ⟨hodd,_,_⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have hE5:=(wn hh (Finset.Subset.refl A) hA hinj
              (F:=hX A p.1 p.2) (δ:=2*(p.2 - p.1))
              (fun r hr=>let b_:=(vc hA hinj hbA haA hba).1 r (fsu _ _ hr);⟨b_.1,b_.2.1,b_.2.2.1⟩)
              (fun r1 h1 r2 h2 hne=>(vc hA hinj hbA haA hba).2.1 r1 (fsu _ _ h1) r2 (fsu _ _ h2) hne)
              (fun r hr=>((vc hA hinj hbA haA hba).1 r (fsu _ _ hr)).2.2.2.1)
              (fun r hr=>⟨((vc hA hinj hbA haA hba).1 r (fsu _ _ hr)).2.2.2.2.1,(mf.mp hr).2⟩)).2.1
            exact (le_of_eq (sum_congr rfl fun r hr=>by
              have hl:=((vc hA hinj hbA haA hba).1 r (fsu _ _ hr)).2.2.2.2.1
              unfold z4;rw[← hl,show #r.1+#r.1=2*#r.1 by omega,pow_mul];norm_num)).trans hE5
        _ = _:=by rw[sct,nsmul_eq_mul];ring
     have hdq:=div_le_div_of_nonneg_right hle (by positivity:(0:ℚ)≤2*d)
     rw[mul_div_assoc] at hdq;change _ - (67 / 256:ℚ)*((#(v3 A (-1) a1):ℚ) / (2*(d:ℚ)))≤0;linarith
    | 25=>
     rw[if_neg (by decide:¬ vd 25=true)];dsimp only[v5,medB,w4];simp only[hcq];rw[haw (-1) a1 (oL rfl),hbp (-1) a1 (oL rfl)];have hle: ∑ p∈v3 A (-1) a1,∑ row∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#row.1+
      (3 / 512:ℚ)* ∑ p∈v3 A (-1) a1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)≤
      (67 / 256+3 / 512:ℚ)*#(v3 A (-1) a1):=by
      rw[mul_sum,← sad]
      calc _≤ ∑ _p∈v3 A (-1) a1,(67 / 256+3 / 512:ℚ):=sum_le_sum fun p hp=>by
            have ⟨hodd,_,_⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have hE5:=(wn hh (Finset.Subset.refl A) hA hinj
              (F:=hX A p.1 p.2) (δ:=2*(p.2 - p.1))
              (fun r hr=>let b_:=(vc hA hinj hbA haA hba).1 r (fsu _ _ hr);⟨b_.1,b_.2.1,b_.2.2.1⟩)
              (fun r1 h1 r2 h2 hne=>(vc hA hinj hbA haA hba).2.1 r1 (fsu _ _ h1) r2 (fsu _ _ h2) hne)
              (fun r hr=>((vc hA hinj hbA haA hba).1 r (fsu _ _ hr)).2.2.2.1)
              (fun r hr=>⟨((vc hA hinj hbA haA hba).1 r (fsu _ _ hr)).2.2.2.2.1,(mf.mp hr).2⟩)).2.2
            have hmr: ∑ r∈hX A p.1 p.2,(1:ℚ) / (4:ℚ)^#r.1= ∑ r∈hX A p.1 p.2,z4 r:=
              sum_congr rfl fun r hr=>by
                have hl:=((vc hA hinj hbA haA hba).1 r (fsu _ _ hr)).2.2.2.2.1
                unfold z4;rw[← hl,show #r.1+#r.1=2*#r.1 by omega,pow_mul];norm_num
            rw[hmr];exact hE5
        _ = _:=by rw[sct,nsmul_eq_mul];ring
     have hdq:=div_le_div_of_nonneg_right hle (by positivity:(0:ℚ)≤2*d)
     change _+(3 / 512:ℚ)*_ - (67 / 256+3 / 512:ℚ)*((#(v3 A (-1) a1):ℚ) / (2*(d:ℚ)))≤0;rw[add_div,mul_div_assoc,mul_div_assoc] at hdq;linarith
    | 26=>
     rw[if_neg (by decide:¬ vd 26=true)];dsimp only[v5];simp only[hcq];rw[hbp (-1) a1 (oL rfl)]
     have hle: ∑ p∈v3 A (-1) a1,(#((hX A p.1 p.2).filter fun row=>#row.1=2):ℚ)≤3*#(v3 A (-1) a1):=by
      calc _≤ ∑ _p∈v3 A (-1) a1,(3:ℚ):=sum_le_sum fun p hp=>by
            have ⟨hodd,_,_⟩:=mf.mp hp;have ⟨hbA,haA,hba⟩:=mo.mp hodd;have hE5:=(wn hh (Finset.Subset.refl A) hA hinj
              (F:=hX A p.1 p.2) (δ:=2*(p.2 - p.1))
              (fun r hr=>let b_:=(vc hA hinj hbA haA hba).1 r (fsu _ _ hr);⟨b_.1,b_.2.1,b_.2.2.1⟩)
              (fun r1 h1 r2 h2 hne=>(vc hA hinj hbA haA hba).2.1 r1 (fsu _ _ h1) r2 (fsu _ _ h2) hne)
              (fun r hr=>((vc hA hinj hbA haA hba).1 r (fsu _ _ hr)).2.2.2.1)
              (fun r hr=>⟨((vc hA hinj hbA haA hba).1 r (fsu _ _ hr)).2.2.2.2.1,(mf.mp hr).2⟩)).1
            exact_mod_cast hE5
        _ = _:=by rw[sct,nsmul_eq_mul];ring
     have hdq:=div_le_div_of_nonneg_right hle (by positivity:(0:ℚ)≤2*d)
     rw[mul_div_assoc] at hdq;change _ - 3*((#(v3 A (-1) a1):ℚ) / (2*(d:ℚ)))≤0;linarith
    | 27 | 28 | 29 | 30 | 31=>
     exact z82 hA hinj hlo hhi hFix uWin
      (by simpa only[nco] using hT_B2)
      (by simpa only[nco] using hB4_V4)
      (by simpa only[nco] using h2T_V4)
      (fun j hj2 hj4=>by simpa only[nco] using hE9_prop j hj2 hj4)
      hi ho hbi hbp (by omega) (by omega) a1 a2 hcp
    | 32 | 33 | 34 | 35=>
     exact z83 hA hinj hlo hhi hFix uWin
      (by simpa only[nco] using hT_B2)
      (by simpa only[nco] using hB4_V4)
      (by simpa only[nco] using h2T_V4)
      (fun j hj2 hj4=>by simpa only[nco] using hE9_prop j hj2 hj4)
      hi ho hbi hbp (by omega) (by omega) a1 a2 hcp
    | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48=>
     exact z84 hA hinj hlo hFix uWin e hCh hu hbu hbz (by omega) (by omega) a1 a2 hcp
    | tid+49=>simp at hdom
 exact hcc
end MED_SEC
def addK (k:Nat) (v:Int) (L:List (Nat×Int)):List (Nat×Int):=
 if v== 0 then L else (k,v) :: L
def vX:Nat→ List (Nat×Int)→ List (Nat×Int)→ List (Nat×Int)
 | 0,xs,ys=>xs++ys
 | _+1,[],ys=>ys
 | _+1,xs,[]=>xs
 | f+1,x :: xs,y :: ys=>
  if x.1< y.1 then x :: vX f xs (y :: ys)
  else if x.1== y.1 then
   let s:=x.2+y.2
   if s== 0 then vX f xs ys else (x.1,s) :: vX f xs ys
  else y :: vX f (x :: xs) ys
def wU (xs ys:List (Nat×Int)):List (Nat×Int):=
 vX (xs.length+ys.length) xs ys
def vP:List (List (Nat×Int))→ List (List (Nat×Int))
 | []=>[]
 | [x]=>[x]
 | x :: y :: rest=>wU x y :: vP rest
def w6:Nat→ List (List (Nat×Int))→ List (Nat×Int)
 | 0,[]=>[]
 | 0,x :: _ => x
 | _+1,[]=>[]
 | _+1,[x]=>x
 | f+1,xs=>w6 f (vP xs)
def wi (L:List (Nat×Int)):List (Nat×Int):=
 w6 L.length (L.map fun x=>[x])
def vR:List Nat→ Nat→ List Nat
 | [],prev=>[prev]
 | x :: xs,prev=>(prev+x) :: vR xs x
def wo:Nat→ List Nat→ List (List Nat)
 | 0,row=>[row]
 | k+1,row=>row :: wo k (vR row 0)
def vi (n:Nat):List (List Nat):=wo n [1]
def vK (tbl:List (List Nat)) (a b:Nat):Nat:=(tbl.getD a []).getD b 0
def vs (tbl:List (List Nat)) (a b:Int):Int:=
 if a<0 || b<0 || b >a then 0 else (vK tbl a.toNat b.toNat:Int)
def we (tbl:List (List Nat)) (n t r i s:Nat):Nat:=
 let h:=s - 2;let d:=medD n
 let c1:=vs tbl (2 - (t:Int)) ((i:Int) - (t:Int))
 let c2:=vs tbl ((n:Int) - 2 - 2*(r:Int)+(t:Int)) ((h:Int) - (r:Int) - (i:Int)+(t:Int))
 (d*(2^(2*r))*c1*c2).toNat
def pKey (m j:Int):Nat:=100+(m+1).toNat*8+(j+2).toNat
def uKey (s:Nat):Nat:=200+s
def qKey (k:Nat):Nat:=300+k
def xKey (m j:Int) (t r:Nat):Nat:=
 1000+((m+1).toNat*8+(j+2).toNat)*200+t*60+r
def rKey (t r:Nat):Nat:=t*60+r
def va (D:Int) (w num den:Int):Int:=(w*num*D).ediv den
def v7 (D:Int) (den:Int):Bool:=den != 0 && D.emod den== 0
def vU (tbl:List (List Nat)) (n hFix:Nat) (D:Int) (r:Nat×Int×Int×Int)
 (pv:List (Nat×Int)×List (Nat×Int)):Bool×List (Nat×Int)×List (Nat×Int):=
 let (tid,a1,a2,y):=r
 let (L,R):=pv
 if y== 0 then (true,L,R) else
 let d:Int:=medD n
 let tN:Int:=mN n
 let addS (A:List (Nat×Int)) (xs:List (Nat×Int)):=xs.foldl (fun a kv=>addK kv.1 kv.2 a) A
 let addI5 (A:List (Nat×Int)) (w:Int):=addS A [(pKey (-1) 4,w),(pKey 1 4,-w),(pKey 1 3,2*w),(1,w)]
 let addI6 (A:List (Nat×Int)) (w:Int):=addS A [(pKey (-1) 5,w),(pKey 1 4,2*w)]
 let addI4p (A:List (Nat×Int)) (w:Int):=addS A [(pKey (-1) 3,w),(pKey 1 3,-w),(pKey 1 2,2*w),(1,-2*w)]
 let addF (A:List (Nat×Int)) (m j:Int) (w:Int) (po eo:Bool):=
  (if po then [0] else [0,1,2]).foldl (fun acc t=>
   (List.range (n / 2+1)).foldl (fun a rk=>
    if v2 n m j t rk && (!eo || (t== 2 || rk< j.toNat)) then addK (xKey m j t rk) w a else a) acc) A
 let addMk (A:List (Nat×Int)) (m j:Int) (rk:Nat) (w:Int):=
  let c:=w*(2^(2*rk):Nat)
  [0,1,2].foldl (fun a t=>if v2 n m j t rk then addK (xKey m j t rk) c a else a) A
 match tid with
 | 0=>(v7 D tN,addK 2 (va D y 10 tN) L,R)
 | 1=>(v7 D tN,addK 2 (va D y 4 tN) L,R)
 | 2=>(v7 D tN,addK 2 (va D y 8 tN) L,R)
 | 3=>(v7 D tN,addS L [(2,va D y 36 tN),(pKey 1 4,va D y (-10*d) tN)],R)
 | 4=>(v7 D tN,addK 1 (va D y (21*d) tN) L,R)
 | 5=>(v7 D 30,addK 0 (-y*(n / 5:Nat)*D) (addI6 (addI5 L (va D y d 5)) (va D y d 6)),R)
 | 6=>(v7 D d,addK 0 (va D y (-(5*(n / 5):Nat)) d) (addI5 L (y*D)),R)
 | 7=>(v7 D d,addK 0 (va D y (-(6*(n / 6):Nat)) d) (addI6 L (y*D)),R)
 | 8=>(v7 D (3*d),addS L [(pKey (-1) 3,y*D),(pKey 1 3,y*D),(pKey (-1) 4,y*D),(pKey 1 4,y*D),(pKey (-1) 5,y*D),(pKey (-1) 2,va D y 1 3),(pKey 1 2,va D y 1 3),(0,va D y (-n) d)],R)
 | 9=>(true,addS L [(2,y*(12 - n:Nat)*D),(pKey 1 4,-y*d*D)],R)
 | 10=>(true,addK 0 (-8*y*D) (addI4p (addK 2 (8*y*D) L) (y*d*D)),R)
 | 11=>(true,addS L [(pKey (-1) 2,y*d*D),(2,27*y*D),(0,-30*y*D)],R)
 | 12=>(v7 D 5,addK 0 (-y*(n / 5:Nat)*D) (addI5 (addK 2 (y*(n / 5:Nat)*D) L) (va D y d 5)),R)
 | 13=>(true,addS L [(2,y*D),(0,-y*D)],R)
 | 14=>(true,addS L [(pKey (-1) 4,3*y*D),(pKey 1 4,-3*y*D),(1,-2*y*D),(pKey 1 3,y*D)],R)
 | 15=>(true,addK 2 (y*D) L,R)
 | 16=>(true,addK 0 (-y*D) (vo.foldl (fun a c=>addK (pKey c.1 c.2) (y*D) a) L),R)
 | 17=>(true,addS (vo.foldl (fun a c=>addK (pKey c.1 c.2) (y*c.2.natAbs*D) a) L) [(pKey 0 0,-2*y*D),(pKey 0 1,-2*y*D)],R)
 | 18=>(true,addS L [(pKey 2 (-2),y*d*D),(pKey 2 0,y*d*D),(0,-y*D)],R)
 | 19=>
  let eta:Int:=if a1== 0 then 1 else 0
  let (ok,L'):=[0,1,2].foldl (fun (ok,acc) t=>
   (List.range (n / 2+1)).foldl (fun (ok',a) rk=>
    if v2 n a1 a2 t rk then
     let den:Int:=vs tbl (2*(rk:Int) - (t:Int) - 2*eta) ((rk:Int) - eta - (if t== 2 then 1 else 0))
     (ok' && v7 D den,addK (xKey a1 a2 t rk) (va D y (2^(2*rk):Nat) den) a)
    else (ok',a)) (ok,acc)) (true,addK (pKey a1 a2) (-y*D) L)
  (ok,L',R)
 | 20=>(v7 D 3072,addK (pKey 0 a1) (va D y (-67) 1024) (addMk (addF L 0 a1 (y*D) false false) 0 a1 2 (va D y (-55) 3072)),R)
 | 21=>(v7 D 6144,addK (pKey 0 a1) (va D y (-137) 2048) (addMk (addMk (addF L 0 a1 (y*D) false false) 0 a1 3 (va D y 3 2048)) 0 a1 2 (va D y (-55) 3072)),R)
 | 22=>(true,addK (pKey 0 a1) (-y*D) (addMk L 0 a1 2 (y*D)),R)
 | 23=>(true,addK (pKey 0 a1) (-y*(3 - a1)*D) (addMk (addMk L 0 a1 3 (y*D)) 0 a1 2 (2*y*D)),R)
 | 24=>(v7 D 256,addK (pKey (-1) a1) (va D y (-67) 256) (addF L (-1) a1 (y*D) false false),R)
 | 25=>(v7 D 512,addK (pKey (-1) a1) (va D y (-137) 512) (addMk (addF L (-1) a1 (y*D) false false) (-1) a1 2 (va D y 3 512)),R)
 | 26=>(true,addK (pKey (-1) a1) (-3*y*D) (addMk L (-1) a1 2 (y*D)),R)
 | 27=>
  let den:Int:=if a1== 1 then 64 else 2^(a1.toNat+2)
  let num:Int:=if a1== 1 then -9 else -1
  (v7 D den,addK (pKey (-1) a1) (va D y num den) (addF L (-1) a1 (y*D) true false),R)
 | 28=>
  let (ok,L'):=(List.range (n / 2+1)).foldl (fun (ok',a) rk=>
   if v2 n (-1) a1 0 rk then
    let den:Int:=vs tbl (2*(rk:Int) - a1) (rk:Int)
    (ok' && v7 D den,addK (xKey (-1) a1 0 rk) (va D y (2^(2*rk):Nat) den) a)
   else (ok',a)) (true,addK (pKey (-1) a1) (-y*D) L)
  (ok,L',R)
 | 29=>
  let den:Int:=128
  let num:Int:=if a1== 1 then -36 else -(18+2^(5 - a1.toNat))
  (v7 D den,addK (pKey (-1) a1) (va D y num den) (addF L (-1) a1 (y*D) false false),R)
 | 30=>(true,addK (pKey (-1) a1) (-2*y*D) (addMk L (-1) a1 2 (y*D)),R)
 | 31=>(v7 D 64,addK (pKey (-1) a1) (va D y (-9) 64) (addF L (-1) a1 (y*D) false true),R)
 | 32=>(v7 D d,addS (addMk L 0 1 2 (2*y*D)) [(pKey 0 1,-y*D),(pKey 1 1,-y*D),(0,va D y (-2) d)],R)
 | 33=>(true,addS L [(1,y*D),(pKey 1 2,-y*D)],R)
 | 34=>(true,addS L [(1,2*y*D),(pKey (-1) 4,-3*y*D),(pKey 1 4,3*y*D)],R)
 | 35=>
  let den:Int:=2^(a1.toNat+2)
  (v7 D den,addS (addF L (-1) a1 (y*D) true false) [(pKey (-1) a1,va D y (-1) den),(pKey 1 a1,va D y 1 den),(1,if a1== 2 then va D y (-1) 16 else 0)],R)
 | 36=>let s:=a1.toNat;(v7 D tN,addS L [(uKey s,y*D),(uKey (n - s),y*D),(3,-y*D),(0,va D y (vK tbl n s:Nat) tN)],R)
 | 37=>(true,addK (uKey a1.toNat) (-y*D) L,R)
 | 38 | 39 | 40=>
  let s:=a1.toNat;let i:=tid - 38
  let R':=[0,1,2].foldl (fun acc t=>
   (List.range (n / 2+1)).foldl (fun a rk=>
    if 1≤ rk && 2*rk+2 - t≤ n then
     let cf:=we tbl n t rk i s
     if cf== 0 then a else addK (rKey t rk) (va D y (-cf) tN) a
    else a) acc) R
  (v7 D tN,L,R')
 | 41=>let h:=a1.toNat - 2;(v7 D tN,addK 0 (va D y (-(n*vK tbl (n - 1) h:Nat)) tN) L,R)
 | 42=>let h:=a1.toNat - 2;(v7 D tN,if h≥1 then addK 0 (va D y (-(n*vK tbl (n - 1) (h - 1):Nat)) tN) L else L,R)
 | 43=>let s:=a1.toNat;let h:=s - 2;(v7 D tN,addS L [(uKey s,-y*D),(uKey (s - 1),y*D),(0,va D y (vK tbl (n - 1) h:Nat) tN)],R)
 | 44=>let s:=a1.toNat;let h:=s - 2;let l:=n - (s - 1);(v7 D tN,addK (qKey (s - 1)) (va D y (n*vK tbl (n - 1) h*l:Nat) tN) L,R)
 | 45=>
  let k:=a1.toNat;let den:Int:=vK tbl (n - 2) (k - 1)
  let R':=(List.range (n / 2+1)).foldl (fun a rk=>
   if 1≤ rk && 2*rk+2≤ n then
    let top:Int:=(2^(2*rk):Nat)*vs tbl ((n:Int) - 2 - 2*(rk:Int)) ((k:Int) - 1 - (rk:Int))
    if top== 0 then a else addK (rKey 0 rk) (va D y (-top) den) a
   else a) R
  (v7 D den,addS L [(qKey k,-y*D),(qKey (n - k),-y*D),(0,y*D)],R')
 | 46=>
  let k:=a1.toNat;let den:Int:=vK tbl (n - 2) (k - 1)
  let R':=(List.range (n / 2+1)).foldl (fun a rk=>
   if 1≤ rk && 2*rk+2≤ n then
    let top:Int:=(rk:Int)*(2^(2*rk):Nat)*vs tbl ((n:Int) - 2 - 2*(rk:Int)) ((k:Int) - 1 - (rk:Int))
    if top== 0 then a else addK (rKey 0 rk) (va D y top den) a
   else a) R
  (v7 D den,addS L [(qKey (k - 1),-y*(k - 1:Nat)*D),(qKey k,y*(k - 1:Nat)*D)],R')
 | 47=>(v7 D 6,addI6 (addK 2 (-y*D) L) (va D y d 6),R)
 | 48=>(true,addS L [(2,y*D),(0,-y*hFix*D)],R)
 | _ => (false,L,R)
def wz (n:Nat) (_D:Int) (L R:List (Nat×Int)):Bool×List (Nat×Int):=
 R.foldl (fun (ok,acc) (tk,w)=>
  let t:=tk / 60;let rk:=tk % 60
  if rk== 1 then
   (ok && t≤2 && w.emod 4== 0,(vo.filter (·.1== (t:Int))).foldl (fun a c=>addK (pKey c.1 c.2) (w.ediv 4) a) acc)
  else
   (ok && t≤2 && rk≤50,(vA.filter fun c=>v2 n c.1 c.2 t rk).foldl (fun a c=>addK (xKey c.1 c.2 t rk) w a) acc)) (true,L)
def ws (n:Nat) (_D:Int) (L:List (Nat×Int)):Bool×Int:=
 let tN:Int:=mN n
 L.foldl (fun (ok,s) (k,v)=>
  if k== 0 then (ok,s+v)
  else if 0≤ v then (ok,s)
  else if k== 2 then (ok && n≤14,s+v)
  else if k== 3 then (ok && tN != 0 && v.emod tN== 0,s+v.ediv tN*(tN - 1))
  else (ok,s+v)) (true,0)
def cC (C:cD) (D:Int):Bool:=
 let aLo:=vk C.n C.uWin;let bHi:=vr C.n;let tbl:=vi C.n
 let (ok1,L1,R1):=C.rows.foldl (fun (ok,pv) r=>
  let (ok',L',R'):=vU tbl C.n C.hFix D r pv
  (ok && ok',L',R')) (true,[],[])
 let (ok2,L2):=wz C.n D L1 (wi R1)
 let L3:=(List.range (bHi+1 - aLo)).foldl (fun acc ds=>
  let s:=aLo+ds;let mz:=vt C.rows C.n aLo s
  if mz== 0 then acc else addK (uKey s) (va D mz 1 (2*C.n)) acc) L2
 let (ok3,lb):=ws C.n D (wi L3)
 ok1 && ok2 && ok3 && v7 D (2*C.n) && C.rows.all (vw C.n C.hFix C.uWin) && 0< lb && 0< D
lemma z95 (row:List Nat) (prev b:Nat) :
 (vR row prev).getD b 0=
  (if b=0 then prev else row.getD (b - 1) 0)+row.getD b 0:=by
 induction row generalizing prev b with
 | nil=>
  cases b with
  | zero=>simp[vR]
  | succ b=>simp[vR]
 | cons x xs ih=>
  cases b with
  | zero=>simp[vR]
  | succ b=>
   simp only[vR,List.getD_cons_succ,ih x b,Nat.add_sub_cancel];cases b <;> simp[List.getD_cons_zero,List.getD_cons_succ]
lemma z96 (k:Nat) (row:List Nat) (a b:Nat)
 (hrow:∀ j,row.getD j 0=Nat.choose (row.length - 1) j) (hlen:0< row.length) :
 a≤ k→((wo k row).getD a []).getD b 0=Nat.choose (row.length - 1+a) b:=by
 induction k generalizing row a with
 | zero=>
  intro ha;have:a=0:=by omega
  subst this;simp only[wo,List.getD_cons_zero,hrow b,Nat.add_zero]
 | succ k ih=>
  intro ha;cases a with
  | zero=>simp only[wo,List.getD_cons_zero,hrow b,Nat.add_zero]
  | succ a=>
   have c:(vR row 0).length=row.length+1:=by
    have aux:∀ (rs:List Nat) (p:Nat),(vR rs p).length=rs.length+1:=by
     intro rs;induction rs with
     | nil=>intro _;rfl
     | cons _ tl iht=>intro p;simp[vR,iht]
    exact aux row 0
   have d:∀ j,(vR row 0).getD j 0=Nat.choose ((vR row 0).length - 1) j:=by
    intro j;rw[z95,c,Nat.add_sub_cancel];cases j with
    | zero=>simp only[itt,za0,hrow 0,Nat.choose_zero_right]
    | succ j=>
     simp only[Nat.succ_ne_zero,itf,Nat.add_sub_cancel,hrow j,hrow (j+1)]
     conv_rhs=>rw[show row.length=(row.length - 1)+1 by omega,Nat.choose_succ_succ]
   simp only[wo,List.getD_cons_succ]
   have h:=ih (vR row 0) a d (by omega) (by omega)
   simpa only[c,show row.length+1 - 1+a=row.length - 1+(a+1) by omega] using h
lemma w9 (n a b:Nat) (ha:a≤ n):vK (vi n) a b=Nat.choose a b:=by
 unfold vK vi
 have h:=z96 n [1] a b (fun j=>by cases j <;> simp) (by decide) ha
 simpa using h
lemma w8 (n:Nat) (a b:Int) (ha:a≤ n):vs (vi n) a b=iComb a b:=by
 unfold vs iComb;split_ifs with h
 · rfl
 · simp only[qbot,dq,not_or,not_lt] at h
   have hba:¬ b >a:=by omega
   rw[w9 n a.toNat b.toNat (by omega)]
lemma wP (n t r i s:Nat) (ht:t≤2) (hr:1≤ r) (hbd:2*r+2 - t≤ n) :
 we (vi n) n t r i s=vO n t r i s:=by
 unfold we vO;dsimp only;have a:vs (vi n) (2 - (t:Int)) ((i:Int) - (t:Int))=iComb (2 - (t:Int)) ((i:Int) - (t:Int)):=
  w8 n _ _ (by omega)
 have b:vs (vi n) ((n:Int) - 2 - 2*(r:Int)+(t:Int)) ((s - 2:Nat) - (r:Int) - (i:Int)+(t:Int))=
  iComb ((n:Int) - 2 - 2*(r:Int)+(t:Int)) ((s - 2:Nat) - (r:Int) - (i:Int)+(t:Int)):=
  w8 n _ _ (by omega)
 rw[a,b]
 exact_mod_cast (Int.toNat_of_nonneg (by positivity:(0:Int)≤(medD n:Int)*(2^(2*r):Int)*
  (iComb (2 - (t:Int)) ((i:Int) - (t:Int)):Int)*
  (iComb ((n:Int) - 2 - 2*(r:Int)+(t:Int)) ((s - 2:Nat) - (r:Int) - (i:Int)+(t:Int)):Int)))
def v4 (V:MedVars) (k:Nat):ℚ:=
 if k== 0 then 1
 else if k== 1 then V.T
 else if k== 2 then V.H
 else if k== 3 then V.rho
 else if k<200 then let i:=k - 100;V.p ((i / 8:Nat) - 1) ((i % 8:Nat) - 2)
 else if k<300 then V.U (k - 200)
 else if k<400 then V.q (k - 300)
 else let a:=k - 1000;let i:=a / 200;let b:=a % 200;V.x ((i / 8:Nat) - 1) ((i % 8:Nat) - 2) (b / 60) (b % 60)
def vn (V:MedVars) (tk:Nat):ℚ:=vu V (tk / 60) (tk % 60)
def v6 (f:Nat→ℚ) (L:List (Nat×Int)):ℚ:=
 (L.map fun kv=>(kv.2:ℚ)*f kv.1).sum
lemma vf (V:MedVars) {m j:Int} (hm:-1≤ m∧m≤2) (hj:-2≤ j∧j≤5) :
 v4 V (pKey m j)=V.p m j:=by
 have hk1:100≤ pKey m j:=by unfold pKey;omega
 have a:pKey m j<200:=by unfold pKey;omega
 unfold v4
 have h0:pKey m j≠0:=by omega
 have h1:pKey m j≠1:=by omega
 have h2:pKey m j≠2:=by omega
 have h3:pKey m j≠3:=by omega
 simp only[beq_iff_eq,h0,h1,h2,h3,itf,a,itt]
 have hd:(pKey m j - 100) / 8=(m+1).toNat:=by unfold pKey;omega
 have hr:(pKey m j - 100) % 8=(j+2).toNat:=by unfold pKey;omega
 rw[hd,hr];congr 1 <;> omega
lemma wf (V:MedVars) {m j:Int} {t r:Nat}
 (hm:-1≤ m∧m≤0) (hj:-2≤ j∧j≤5) (ht:t≤2) (hr:r≤50) :
 v4 V (xKey m j t r)=V.x m j t r:=by
 have hk:1000≤ xKey m j t r:=by unfold xKey;omega
 unfold v4
 have h0:xKey m j t r≠0:=by omega
 have h1:xKey m j t r≠1:=by omega
 have h2:xKey m j t r≠2:=by omega
 have h3:xKey m j t r≠3:=by omega
 simp only[beq_iff_eq,h0,h1,h2,h3,itf,show ¬ xKey m j t r<200 by omega,
  show ¬ xKey m j t r<300 by omega,show ¬ xKey m j t r<400 by omega]
 have ha:xKey m j t r - 1000=((m+1).toNat*8+(j+2).toNat)*200+(t*60+r):=by
  unfold xKey;omega
 rw[ha];have a:(((m+1).toNat*8+(j+2).toNat)*200+(t*60+r)) / 200=
  (m+1).toNat*8+(j+2).toNat:=by omega
 have b:(((m+1).toNat*8+(j+2).toNat)*200+(t*60+r)) % 200=t*60+r:=by omega
 rw[a,b]
 have c:((m+1).toNat*8+(j+2).toNat) / 8=(m+1).toNat:=by omega
 have d:((m+1).toNat*8+(j+2).toNat) % 8=(j+2).toNat:=by omega
 have e:(t*60+r) / 60=t:=by omega
 have f:(t*60+r) % 60=r:=by omega
 rw[c,d,e,f]
 have g:(((m+1).toNat:Nat):Int) - 1=m:=by omega
 have h:(((j+2).toNat:Nat):Int) - 2=j:=by omega
 rw[g,h]
lemma wl (V:MedVars) {s:Nat} (hs:s<100):v4 V (uKey s)=V.U s:=by
 unfold v4 uKey
 simp only[beq_iff_eq,show 200+s≠0 by omega,show 200+s≠1 by omega,
  show 200+s≠2 by omega,show 200+s≠3 by omega,
  show ¬ 200+s<200 by omega,show 200+s<300 by omega,itf,itt]
 rw[Nat.add_sub_cancel_left]
lemma wu (V:MedVars) {k:Nat} (hk:k<100):v4 V (qKey k)=V.q k:=by
 unfold v4 qKey
 simp only[beq_iff_eq,show 300+k≠0 by omega,show 300+k≠1 by omega,
  show 300+k≠2 by omega,show 300+k≠3 by omega,
  show ¬ 300+k<200 by omega,show ¬ 300+k<300 by omega,show 300+k<400 by omega,
  itf,itt]
 rw[Nat.add_sub_cancel_left]
lemma vl (f:Nat→ℚ) (k:Nat) (v:Int) (L:List (Nat×Int)) :
 v6 f (addK k v L)=(v:ℚ)*f k+v6 f L:=by
 unfold addK;by_cases hv:v=0
 · subst hv;simp[v6]
 · simp[hv,v6]
lemma za2 (f:Nat→ℚ):∀ (fuel:Nat) (xs ys:List (Nat×Int)),
 v6 f (vX fuel xs ys)=v6 f xs+v6 f ys:=by
 intro fuel;induction fuel with
 | zero=>intro xs ys;simp[vX,v6,List.map_append,List.sum_append]
 | succ fuel ih=>
  intro xs ys;cases xs with
  | nil=>simp[vX,v6]
  | cons x xs=>cases ys with
   | nil=>simp[vX,v6]
   | cons y ys=>
    unfold vX;by_cases h1:x.1< y.1
    · rw[if_pos h1];have hi:=ih xs (y :: ys);unfold v6 at hi ⊢;simp only[qmc,qsc] at hi ⊢;linarith
    · rw[if_neg h1];by_cases h2:x.1=y.1
      · rw[if_pos (by simp[h2])];by_cases h3:x.2+y.2=0
        · rw[if_pos (by simp[h3])];have hi:=ih xs ys;unfold v6 at hi ⊢;simp only[qmc,qsc,h2]
          have hxy:((x.2:ℚ)+(y.2:ℚ))*f y.1=0:=by
           have h0:(x.2:ℚ)+(y.2:ℚ)=0:=by exact_mod_cast h3
           rw[h0,zero_mul]
          linarith
        · rw[if_neg (by simp[h3])];have hi:=ih xs ys;unfold v6 at hi ⊢;simp only[qmc,qsc,h2];push_cast;linarith
      · rw[if_neg (by simp[h2])];have hi:=ih (x :: xs) ys;unfold v6 at hi ⊢;simp only[qmc,qsc] at hi ⊢;linarith
lemma wS (f:Nat→ℚ) (L:List (Nat×Int)) :
 v6 f (wi L)=v6 f L:=by
 have hp:∀ (xs:List (List (Nat×Int))),
  ((vP xs).map (v6 f)).sum=(xs.map (v6 f)).sum:=by
  intro xs;induction xs using vP.induct with
  | case1=>simp[vP]
  | case2 x=>simp[vP]
  | case3 x y rest ih=>
   simp only[vP,qmc,qsc,wU,za2,ih];ring
 have ha:∀ (fuel:Nat) (xs:List (List (Nat×Int))),xs.length≤2^fuel→
  v6 f (w6 fuel xs)=(xs.map (v6 f)).sum:=by
  intro fuel;induction fuel with
  | zero=>intro xs hx;cases xs with
   | nil=>simp[w6,v6]
   | cons x tl=>cases tl with | nil=>simp[w6] | cons _ _ => simp at hx
  | succ fuel ih=>
   intro xs hx;cases xs with
   | nil=>simp[w6,v6]
   | cons x tl=>cases tl with
    | nil=>simp[w6]
    | cons y rest=>
     have hlen:(vP (x :: y :: rest)).length≤(x :: y :: rest).length / 2+(x :: y :: rest).length % 2:=by
      have aux:∀ (zs:List (List (Nat×Int))),(vP zs).length=(zs.length+1) / 2:=by
       intro zs;induction zs using vP.induct with
       | case1=>rfl
       | case2 x=>simp[vP]
       | case3 _ _ rs ihs=>simp[vP,ihs];omega
      have:=aux (x :: y :: rest);omega
     have hpow:2^(fuel+1)=2*2^fuel:=by rw[pow_succ];ring
     have a:(vP (x :: y :: rest)).length≤2^fuel:=by omega
     simp only[w6,ih _ a,hp]
 unfold wi;have a:L.length≤2^L.length:=Nat.le_of_lt (Nat.lt_two_pow_self)
 rw[ha L.length _ (by simpa using a),List.map_map];have b:(v6 f ∘ fun x=>[x])=fun x=>(x.2:ℚ)*f x.1:=
  funext fun x=>by simp[v6]
 rw[b];rfl
lemma vm {D w num den:Int} (hD:D≠0) (hok:v7 D den=true) :
 (va D w num den:ℚ)=(D:ℚ)*(w:ℚ)*((num:ℚ) / (den:ℚ)):=by
 simp only[v7,qba,bne_iff_ne,beq_iff_eq] at hok;have ⟨hdne,hmod⟩:=hok
 have a:den*va D w num den=w*num*D:=by
  unfold va;have b:den∣D:=Int.dvd_of_emod_eq_zero hmod;have c:den∣w*num*D:=dvd_mul_of_dvd_right b _;exact Int.mul_ediv_cancel' c
 have hq:(den:ℚ)*(va D w num den:ℚ)=(w:ℚ)*(num:ℚ)*(D:ℚ):=by
  exact_mod_cast a
 have d:(den:ℚ)≠0:=by exact_mod_cast hdne
 field_simp[d];linarith
lemma w3 (f:Nat→ℚ) {α:Type*} (L:List α) (k:α→ Nat) (v:α→ Int) (A:List (Nat×Int)) :
 v6 f (L.foldl (fun a x=>addK (k x) (v x) a) A)=
  v6 f A+(L.map fun x=>(v x:ℚ)*f (k x)).sum:=by
 induction L generalizing A with
 | nil=>simp
 | cons x tl ih=>simp only[lfc,qmc,qsc,ih,vl];ring
lemma w7 (V:MedVars) (hn:V.n≤99) (D:Int) (m j:Int)
 (hm:-1≤ m∧m≤0) (hj:-2≤ j∧j≤5) (y:Int) (po eo:Bool) (A:List (Nat×Int)) :
 v6 (v4 V) ((if po then [0] else [0,1,2]).foldl (fun acc t=>
  (List.range (V.n / 2+1)).foldl (fun a rk=>
   if v2 V.n m j t rk && (!eo || (t== 2 || rk< j.toNat)) then addK (xKey m j t rk) (y*D) a else a) acc) A)=
 v6 (v4 V) A+(D:ℚ)*(y:ℚ)*(if po then [0] else [0,1,2]).foldl (fun acc t=>
  (List.range (V.n / 2+1)).foldl (fun a rk=>
   if v2 V.n m j t rk && (!eo || (t== 2 || rk< j.toNat)) then a+V.x m j t rk else a) acc) 0:=by
 have b:∀ t∈(if po then [0] else [0,1,2]:List Nat),t≤2:=by cases po <;> decide
 have c:∀ (t:Nat) (L:List Nat) (x0:ℚ),
  L.foldl (fun a rk=>if v2 V.n m j t rk && (!eo || (t== 2 || rk< j.toNat)) then a+V.x m j t rk else a) x0=
  x0+L.foldl (fun a rk=>if v2 V.n m j t rk && (!eo || (t== 2 || rk< j.toNat)) then a+V.x m j t rk else a) 0:=by
  intro t L;induction L with | nil=>intro _;simp | cons rk tl ih=>
   intro x0;simp only[lfc];split_ifs
   · rw[ih (x0+_),ih (0+_)];ring
   · exact ih x0
 have stepR:∀ (t:Nat),t≤2→∀ (rs:List Nat),(∀ r∈rs,r≤50)→∀ (aL:List (Nat×Int)) (aQ:ℚ),
  v6 (v4 V) (rs.foldl (fun a rk=>
   if v2 V.n m j t rk && (!eo || (t== 2 || rk< j.toNat)) then addK (xKey m j t rk) (y*D) a else a) aL)=
  v6 (v4 V) aL+(D:ℚ)*(y:ℚ)*(rs.foldl (fun a rk=>
   if v2 V.n m j t rk && (!eo || (t== 2 || rk< j.toNat)) then a+V.x m j t rk else a) aQ - aQ):=by
  intro t ht rs;induction rs with | nil=>intro _ _ _;simp | cons rk tl ih=>
   intro f aL aQ;simp only[lfc]
   have hr:=f rk (by simp);have d:∀ r' ∈tl,r' ≤50:=fun r' hr' =>f r' (by simp[hr'])
   split_ifs
   · rw[ih d,vl,wf V hm hj ht hr,c t tl (aQ+_),c t tl 0];push_cast;ring
   · exact ih d aL aQ
 have stepT:∀ (ts:List Nat),(∀ t∈ts,t≤2)→∀ (aL:List (Nat×Int)) (aQ:ℚ),
  v6 (v4 V) (ts.foldl (fun acc t=>(List.range (V.n / 2+1)).foldl (fun a rk=>
   if v2 V.n m j t rk && (!eo || (t== 2 || rk< j.toNat)) then addK (xKey m j t rk) (y*D) a else a) acc) aL)=
  v6 (v4 V) aL+(D:ℚ)*(y:ℚ)*(ts.foldl (fun acc t=>(List.range (V.n / 2+1)).foldl (fun a rk=>
   if v2 V.n m j t rk && (!eo || (t== 2 || rk< j.toNat)) then a+V.x m j t rk else a) acc) aQ - aQ):=by
  intro ts;induction ts with | nil=>intro _ aL aQ;simp | cons t tl iht=>
   intro g aL aQ;simp only[lfc]
   have h1:=stepR t (g t (by simp)) (List.range (V.n / 2+1)) (fun r hr=>by have:=List.mem_range.mp hr;omega) aL aQ
   have h2:=iht (fun t' h' =>g t' (by simp[h']))
    ((List.range (V.n / 2+1)).foldl (fun a rk=>if v2 V.n m j t rk && (!eo || (t== 2 || rk< j.toNat)) then addK (xKey m j t rk) (y*D) a else a) aL)
    ((List.range (V.n / 2+1)).foldl (fun a rk=>if v2 V.n m j t rk && (!eo || (t== 2 || rk< j.toNat)) then a+V.x m j t rk else a) aQ)
   rw[h2,h1];ring
 have e:=stepT _ b A 0;simpa only[sub_zero] using e
lemma w2 (V:MedVars) (m j:Int) (hm:-1≤ m∧m≤0) (hj:-2≤ j∧j≤5)
 (rk:Nat) (hrk:rk≤50) (w:Int) (A:List (Nat×Int)) :
 v6 (v4 V) ([0,1,2].foldl (fun a t=>if v2 V.n m j t rk then addK (xKey m j t rk) (w*(2^(2*rk):Nat)) a else a) A)=
 v6 (v4 V) A+(w:ℚ)*((2^(2*rk):Nat):ℚ)*
  ((if v2 V.n m j 0 rk then V.x m j 0 rk else 0)+
   (if v2 V.n m j 1 rk then V.x m j 1 rk else 0)+
   (if v2 V.n m j 2 rk then V.x m j 2 rk else 0)):=by
 simp only[lfc,List.foldl_nil]
 have h0:=wf V hm hj (by decide:0≤2) hrk
 have h1:=wf V hm hj (by decide:1≤2) hrk
 have h2:=wf V hm hj (by decide:2≤2) hrk
 by_cases c0:v2 V.n m j 0 rk <;> by_cases c1:v2 V.n m j 1 rk <;> by_cases c2:v2 V.n m j 2 rk <;>
  simp only[c0,c1,c2,itt,itf,bft,vl,h0,h1,h2] <;> push_cast <;> ring
def v8 (V:MedVars) (tid:Nat) (a1:Int):ℚ:=
 let sumZ (s:Nat) (f:Nat→ Nat→ℚ):ℚ:=
  (zL V.n s).foldl (fun acc p=>acc+f p.1 p.2*V.Z s p.1 p.2) 0
 let sumV (s:Nat) (f:Nat→ℚ):ℚ:=
  (xV V.n s).foldl (fun acc x=>acc+f x*V.v s x) 0
 match tid with
 | 0=>-sumZ 5 (fun x y=>if 3≤ x && 1≤ y then 1 else 0)
 | 1=>-sumZ 5 (fun x _ => if 4≤ x then 1 else 0)
 | 2 | 3=>-sumZ 6 (fun x _ => if 4≤ x then 1 else 0)
 | 4=>-sumZ 4 (fun x _ => if 3≤ x then 1 else 0)
 | 37=>sumZ a1.toNat (fun _ _ => 1)
 | 38=>sumZ a1.toNat (fun x _ => ((x*(x - 1) / 2:Nat):ℚ))
 | 39=>sumZ a1.toNat (fun x y=>((x*y:Nat):ℚ))
 | 40=>sumZ a1.toNat (fun _ y=>((y*(y - 1) / 2:Nat):ℚ))
 | 41=>sumZ a1.toNat (fun x _ => (x:ℚ))
 | 42=>sumZ a1.toNat (fun _ y=>(y:ℚ))
 | 43=>sumV a1.toNat (fun _ => 1)
 | 44=>-sumV a1.toNat (fun x=>((V.n*x:Nat):ℚ))
 | _ => 0
set_option maxHeartbeats 1200000 in
lemma za9 (V:MedVars) (hn99:V.n≤99) (D:Int) (hD:D≠0)
 (r:Nat×Int×Int×Int) (hvr:vw V.n V.hFix V.uWin r=true)
 (L R:List (Nat×Int))
 (hok:(vU (vi V.n) V.n V.hFix D r (L,R)).1=true) :
 v6 (v4 V) (vU (vi V.n) V.n V.hFix D r (L,R)).2.1+
 v6 (vn V) (vU (vi V.n) V.n V.hFix D r (L,R)).2.2+
 (D:ℚ)*(r.2.2.2:ℚ)*v8 V r.1 r.2.1=
 v6 (v4 V) L+v6 (vn V) R+(D:ℚ)*(r.2.2.2:ℚ)*v5 V r.1 r.2.1 r.2.2.1:=by
 rcases r with ⟨tid,a1,a2,y⟩;by_cases hy:y=0
 · subst hy;simp[vU]
 unfold vw at hvr;dsimp only at hvr;simp only[qba] at hvr;have e:=hvr.1.2
 have f:∀ c∈vo,-1≤ c.1∧c.1≤2∧-2≤ c.2∧c.2≤5:=by decide
 have k:∀ (A:List (Nat×Int)) (w:Int),
  v6 (v4 V) ([(pKey (-1) 4,w),(pKey 1 4,-w),(pKey 1 3,2*w),(1,w)].foldl (fun a kv=>addK kv.1 kv.2 a) A)=
  v6 (v4 V) A+(w:ℚ)*wd V:=fun A w=>by
  rw[w3];simp only[qmc,qmn,qsc,qsn,az0,wd,
   vf V (by omega:-1≤(-1:Int)∧(-1:Int)≤2) (by omega:-2≤(4:Int)∧(4:Int)≤5),
   vf V (by omega:-1≤(1:Int)∧(1:Int)≤2) (by omega:-2≤(4:Int)∧(4:Int)≤5),
   vf V (by omega:-1≤(1:Int)∧(1:Int)≤2) (by omega:-2≤(3:Int)∧(3:Int)≤5),
   show v4 V 1=V.T by simp[v4]];push_cast;ring
 have l:∀ (A:List (Nat×Int)) (w:Int),
  v6 (v4 V) ([(pKey (-1) 5,w),(pKey 1 4,2*w)].foldl (fun a kv=>addK kv.1 kv.2 a) A)=
  v6 (v4 V) A+(w:ℚ)*vZ V:=fun A w=>by
  rw[w3];simp only[qmc,qmn,qsc,qsn,az0,vZ,
   vf V (by omega:-1≤(-1:Int)∧(-1:Int)≤2) (by omega:-2≤(5:Int)∧(5:Int)≤5),
   vf V (by omega:-1≤(1:Int)∧(1:Int)≤2) (by omega:-2≤(4:Int)∧(4:Int)≤5)];push_cast;ring
 have o:∀ (A:List (Nat×Int)) (w:Int),
  v6 (v4 V) ([(pKey (-1) 3,w),(pKey 1 3,-w),(pKey 1 2,2*w),(1,-2*w)].foldl (fun a kv=>addK kv.1 kv.2 a) A)=
  v6 (v4 V) A+(w:ℚ)*wb V:=fun A w=>by
  rw[w3];simp only[qmc,qmn,qsc,qsn,az0,wb,
   vf V (by omega:-1≤(-1:Int)∧(-1:Int)≤2) (by omega:-2≤(3:Int)∧(3:Int)≤5),
   vf V (by omega:-1≤(1:Int)∧(1:Int)≤2) (by omega:-2≤(3:Int)∧(3:Int)≤5),
   vf V (by omega:-1≤(1:Int)∧(1:Int)≤2) (by omega:-2≤(2:Int)∧(2:Int)≤5),
   show v4 V 1=V.T by simp[v4]];push_cast;ring
 have hS:=fun (A:List (Nat×Int)) (xs:List (Nat×Int))=>w3 (v4 V) xs Prod.fst Prod.snd A;have s:∀ (P:Nat→ Prop) [DecidablePred P] (g:Nat→ℚ) (L:List Nat) (x0:ℚ),
  L.foldl (fun a rk=>if P rk then a+g rk else a) x0=x0+L.foldl (fun a rk=>if P rk then a+g rk else a) 0:=by
  intro P _ g L;induction L with | nil=>intro _;simp | cons rk tl ih=>
   intro x0;simp only[lfc];split_ifs
   · rw[ih (x0+_),ih (0+_)];ring
   · exact ih x0
 unfold vU at hok ⊢
 simp only[show (y== 0)=false by simp[hy],bft,itf] at hok ⊢
 match tid with
 | 0=>
  simp only[v8,v5,vl,show v4 V 2=V.H by simp[v4],vm hD hok];push_cast;ring
 | 1=>
  simp only[v8,v5,vl,show v4 V 2=V.H by simp[v4],vm hD hok];push_cast;ring
 | 2=>
  simp only[v8,v5,vl,show v4 V 2=V.H by simp[v4],vm hD hok];push_cast;ring
 | 3=>
  simp only[v8,v5,hS,qmc,qmn,qsc,qsn,az0,
   show v4 V 2=V.H by simp[v4],
   vf V (by omega:-1≤(1:Int)∧(1:Int)≤2) (by omega:-2≤(4:Int)∧(4:Int)≤5),
   vm hD hok];push_cast;ring
 | 4=>
  simp only[v8,v5,vl,show v4 V 1=V.T by simp[v4],vm hD hok];push_cast;ring
 | 5=>
  change v7 D 30=true at hok;simp only[v7,qba,bne_iff_ne,beq_iff_eq] at hok;have v:(30:Int)∣D:=Int.dvd_of_emod_eq_zero hok.2
  have h5:v7 D 5=true:=by simp only[v7,qba,bne_iff_ne,beq_iff_eq];exact ⟨by decide,Int.emod_eq_zero_of_dvd ((show (5:Int)∣30 by decide).trans v)⟩
  have h6:v7 D 6=true:=by simp only[v7,qba,bne_iff_ne,beq_iff_eq];exact ⟨by decide,Int.emod_eq_zero_of_dvd ((show (6:Int)∣30 by decide).trans v)⟩
  simp only[v8,v5,vl,l,k,show v4 V 0=1 by simp[v4],vm hD h5,vm hD h6,Int.cast_mul,Int.cast_neg,Int.cast_natCast];ring
 | 6=>
  change v7 D (medD V.n:Int)=true at hok
  simp only[v8,v5,vl,k,show v4 V 0=1 by simp[v4],vm hD hok,Int.cast_mul,Int.cast_neg,Int.cast_natCast];ring
 | 7=>
  change v7 D (medD V.n:Int)=true at hok
  simp only[v8,v5,vl,l,show v4 V 0=1 by simp[v4],vm hD hok,Int.cast_mul,Int.cast_neg,Int.cast_natCast];ring
 | 8=>
  change v7 D (3*(medD V.n:Int))=true at hok;simp only[v7,qba,bne_iff_ne,beq_iff_eq] at hok;have hb:(3*(medD V.n:Int))∣D:=Int.dvd_of_emod_eq_zero hok.2
  have he:(medD V.n:Int)≠0:=fun h0=>hok.1 (by simp[h0])
  have h3:v7 D 3=true:=by simp only[v7,qba,bne_iff_ne,beq_iff_eq];exact ⟨by decide,Int.emod_eq_zero_of_dvd ((dvd_mul_right 3 _).trans hb)⟩
  have hd:v7 D (medD V.n:Int)=true:=by simp only[v7,qba,bne_iff_ne,beq_iff_eq];exact ⟨he,Int.emod_eq_zero_of_dvd ((dvd_mul_left _ 3).trans hb)⟩
  simp only[v8,v5,hS,qmc,qmn,qsc,qsn,az0,
   show v4 V 0=1 by simp[v4],
   vf V (by omega:-1≤(-1:Int)∧(-1:Int)≤2) (by omega:-2≤(2:Int)∧(2:Int)≤5),
   vf V (by omega:-1≤(1:Int)∧(1:Int)≤2) (by omega:-2≤(2:Int)∧(2:Int)≤5),
   vf V (by omega:-1≤(-1:Int)∧(-1:Int)≤2) (by omega:-2≤(3:Int)∧(3:Int)≤5),
   vf V (by omega:-1≤(1:Int)∧(1:Int)≤2) (by omega:-2≤(3:Int)∧(3:Int)≤5),
   vf V (by omega:-1≤(-1:Int)∧(-1:Int)≤2) (by omega:-2≤(4:Int)∧(4:Int)≤5),
   vf V (by omega:-1≤(1:Int)∧(1:Int)≤2) (by omega:-2≤(4:Int)∧(4:Int)≤5),
   vf V (by omega:-1≤(-1:Int)∧(-1:Int)≤2) (by omega:-2≤(5:Int)∧(5:Int)≤5),
   vm hD h3,vm hD hd];push_cast;ring
 | 9=>
  simp only[v8,v5,hS,qmc,qmn,qsc,qsn,az0,
   show v4 V 2=V.H by simp[v4],
   vf V (by omega:-1≤(1:Int)∧(1:Int)≤2) (by omega:-2≤(4:Int)∧(4:Int)≤5)];push_cast;ring
 | 10=>
  simp only[v8,v5,vl,o,show v4 V 0=1 by simp[v4],show v4 V 2=V.H by simp[v4]];push_cast;ring
 | 11=>
  simp only[v8,v5,hS,qmc,qmn,qsc,qsn,az0,
   show v4 V 0=1 by simp[v4],show v4 V 2=V.H by simp[v4],
   vf V (by omega:-1≤(-1:Int)∧(-1:Int)≤2) (by omega:-2≤(2:Int)∧(2:Int)≤5)];push_cast;ring
 | 12=>
  change v7 D 5=true at hok
  simp only[v8,v5,vl,k,show v4 V 0=1 by simp[v4],show v4 V 2=V.H by simp[v4],vm hD hok,Int.cast_mul,Int.cast_neg,Int.cast_natCast];ring
 | 13=>
  simp only[v8,v5,hS,qmc,qmn,qsc,qsn,az0,
   show v4 V 0=1 by simp[v4],show v4 V 2=V.H by simp[v4]];push_cast;ring
 | 14=>
  simp only[v8,v5,hS,qmc,qmn,qsc,qsn,az0,
   show v4 V 1=V.T by simp[v4],
   vf V (by omega:-1≤(-1:Int)∧(-1:Int)≤2) (by omega:-2≤(4:Int)∧(4:Int)≤5),
   vf V (by omega:-1≤(1:Int)∧(1:Int)≤2) (by omega:-2≤(4:Int)∧(4:Int)≤5),
   vf V (by omega:-1≤(1:Int)∧(1:Int)≤2) (by omega:-2≤(3:Int)∧(3:Int)≤5)];push_cast;ring
 | 15=>
  simp only[v8,v5,vl,show v4 V 2=V.H by simp[v4]];push_cast;ring
 | 16=>
  have hf:∀ (cs:List (Int×Int)),(∀ c∈cs,-1≤ c.1∧c.1≤2∧-2≤ c.2∧c.2≤5)→∀ (init:ℚ),
   (cs.map fun c=>((y*D:Int):ℚ)*v4 V (pKey c.1 c.2)).sum+(D:ℚ)*(y:ℚ)*init=
   (D:ℚ)*(y:ℚ)*cs.foldl (fun acc c=>acc+V.p c.1 c.2) init:=fun cs hcs=>by
   induction cs with | nil=>intro _;simp | cons c tl ih=>
    intro init;have hc:=hcs c (by simp)
    simp only[qmc,qsc,lfc,vf V ⟨hc.1,hc.2.1⟩ ⟨hc.2.2.1,hc.2.2.2⟩]
    rw[← ih (fun d hd=>hcs d (by simp[hd])) (init+V.p c.1 c.2)];push_cast;ring
  simp only[v8,v5,vl,w3,show v4 V 0=1 by simp[v4]];have h0:=hf vo f 0;push_cast at h0 ⊢;linarith
 | 17=>
  have hf:∀ (cs:List (Int×Int)),(∀ c∈cs,-1≤ c.1∧c.1≤2∧-2≤ c.2∧c.2≤5)→∀ (init:ℚ),
   (cs.map fun c=>((y*c.2.natAbs*D:Int):ℚ)*v4 V (pKey c.1 c.2)).sum+(D:ℚ)*(y:ℚ)*init=
   (D:ℚ)*(y:ℚ)*cs.foldl (fun acc c=>acc+(c.2.natAbs:ℚ)*V.p c.1 c.2) init:=fun cs hcs=>by
   induction cs with
   | nil=>intro init;simp
   | cons c tl ih=>
    intro init;have hc:=hcs c (by simp)
    simp only[qmc,qsc,lfc,vf V ⟨hc.1,hc.2.1⟩ ⟨hc.2.2.1,hc.2.2.2⟩]
    rw[← ih (fun d hd=>hcs d (by simp[hd])) (init+(c.2.natAbs:ℚ)*V.p c.1 c.2)];simp only[Int.cast_mul,Int.cast_natCast];ring
  simp only[v8,v5,hS,w3,qmc,qmn,qsc,qsn,az0,
   vf V (by omega:-1≤(0:Int)∧(0:Int)≤2) (by omega:-2≤(0:Int)∧(0:Int)≤5),
   vf V (by omega:-1≤(0:Int)∧(0:Int)≤2) (by omega:-2≤(1:Int)∧(1:Int)≤5)]
  have h0:=hf vo f 0;push_cast at h0 ⊢;linarith
 | 18=>
  simp only[v8,v5,hS,qmc,qmn,qsc,qsn,az0,
   show v4 V 0=1 by simp[v4],
   vf V (by omega:-1≤(2:Int)∧(2:Int)≤2) (by omega:-2≤(-2:Int)∧(-2:Int)≤5),
   vf V (by omega:-1≤(2:Int)∧(2:Int)≤2) (by omega:-2≤(0:Int)∧(0:Int)≤5)];push_cast;ring
 | 19=>
  simp only[qba,List.elem_eq_contains,List.contains_eq_mem,dq] at e
  have hm:-1≤ a1∧a1≤0:=by simp only[qbot,beq_iff_eq] at e;omega
  have hg:-2≤ a2∧a2≤5:=(by decide:∀ c∈vA,-2≤ c.2∧c.2≤5) (a1,a2) e.2
  let eta:Int:=if a1== 0 then 1 else 0
  let denF (t rk:Nat):Int:=iComb (2*(rk:Int) - (t:Int) - 2*eta) ((rk:Int) - eta - (if t== 2 then 1 else 0))
  have hR:∀ (rs:List Nat) (t:Nat),t≤2→(∀ rk∈rs,rk≤ V.n / 2)→∀ (ok0:Bool) (aL:List (Nat×Int)) (aQ:ℚ),
   (rs.foldl (fun (ok',a) rk=>
    if v2 V.n a1 a2 t rk then
     let den:=vs (vi V.n) (2*(rk:Int) - (t:Int) - 2*eta) ((rk:Int) - eta - (if t== 2 then 1 else 0))
     (ok' && v7 D den,addK (xKey a1 a2 t rk) (va D y (2^(2*rk):Nat) den) a)
    else (ok',a)) (ok0,aL)).1=true→
   v6 (v4 V) (rs.foldl (fun (ok',a) rk=>
    if v2 V.n a1 a2 t rk then
     let den:=vs (vi V.n) (2*(rk:Int) - (t:Int) - 2*eta) ((rk:Int) - eta - (if t== 2 then 1 else 0))
     (ok' && v7 D den,addK (xKey a1 a2 t rk) (va D y (2^(2*rk):Nat) den) a)
    else (ok',a)) (ok0,aL)).2=
   v6 (v4 V) aL+(D:ℚ)*(y:ℚ)*(rs.foldl (fun a rk=>
    if v2 V.n a1 a2 t rk then a+((2^(2*rk):Nat):ℚ) / (denF t rk:ℚ)*V.x a1 a2 t rk else a) aQ - aQ):=by
   intro rs t ht;induction rs with
   | nil=>intro _ _ _ _ _;simp
   | cons rk tl ih=>
    intro hrs ok0 aL aQ hok';simp only[lfc] at hok' ⊢
    have hh:rk≤ V.n / 2:=hrs rk (by simp)
    have hi:∀ r' ∈tl,r' ≤ V.n / 2:=fun r' hr' =>hrs r' (by simp[hr'])
    by_cases hvx:v2 V.n a1 a2 t rk=true
    · rw[if_pos hvx] at hok' ⊢;rw[if_pos hvx]
      have hj:ok0=true∧v7 D (vs (vi V.n) (2*(rk:Int) - (t:Int) - 2*eta) ((rk:Int) - eta - (if t== 2 then 1 else 0)))=true:=by
       have hl:∀ (zs:List Nat) (b:Bool) (acc:List (Nat×Int)),
        (zs.foldl (fun (ok',a) r' =>if v2 V.n a1 a2 t r' then
         let den:=vs (vi V.n) (2*(r':Int) - (t:Int) - 2*eta) ((r':Int) - eta - (if t== 2 then 1 else 0))
         (ok' && v7 D den,addK (xKey a1 a2 t r') (va D y (2^(2*r'):Nat) den) a) else (ok',a)) (b,acc)).1=true→ b=true:=by
        intro zs;induction zs with | nil=>intro _ _ h;exact h | cons z zs ihz=>
         intro b acc h;simp only[lfc] at h;by_cases hz:v2 V.n a1 a2 t z=true
         · rw[if_pos hz] at h;exact (qba .. |>.mp (ihz _ _ h)).1
         · rw[if_neg hz] at h;exact ihz _ _ h
       exact qba .. |>.mp (hl tl _ _ hok')
      have hn:vs (vi V.n) (2*(rk:Int) - (t:Int) - 2*eta) ((rk:Int) - eta - (if t== 2 then 1 else 0))=denF t rk:=
       w8 V.n _ _ (by dsimp[eta];split_ifs <;> omega)
      rw[ih hi _ _ _ hok',vl,wf V hm hg ht (by omega),hn,vm hD (hn ▸ hj.2),
       s (fun r' =>v2 V.n a1 a2 t r' =true) _ tl (aQ+_),s (fun r' =>v2 V.n a1 a2 t r' =true) _ tl 0]
      push_cast;ring
    · rw[if_neg hvx] at hok' ⊢;rw[if_neg hvx];exact ih hi _ _ _ hok'
  have hT:∀ (ts:List Nat),(∀ t∈ts,t≤2)→∀ (ok0:Bool) (aL:List (Nat×Int)) (aQ:ℚ),
   (ts.foldl (fun (ok,acc) t=>(List.range (V.n / 2+1)).foldl (fun (ok',a) rk=>
    if v2 V.n a1 a2 t rk then
     let den:=vs (vi V.n) (2*(rk:Int) - (t:Int) - 2*eta) ((rk:Int) - eta - (if t== 2 then 1 else 0))
     (ok' && v7 D den,addK (xKey a1 a2 t rk) (va D y (2^(2*rk):Nat) den) a) else (ok',a)) (ok,acc)) (ok0,aL)).1=true→
   v6 (v4 V) (ts.foldl (fun (ok,acc) t=>(List.range (V.n / 2+1)).foldl (fun (ok',a) rk=>
    if v2 V.n a1 a2 t rk then
     let den:=vs (vi V.n) (2*(rk:Int) - (t:Int) - 2*eta) ((rk:Int) - eta - (if t== 2 then 1 else 0))
     (ok' && v7 D den,addK (xKey a1 a2 t rk) (va D y (2^(2*rk):Nat) den) a) else (ok',a)) (ok,acc)) (ok0,aL)).2=
   v6 (v4 V) aL+(D:ℚ)*(y:ℚ)*(ts.foldl (fun acc t=>(List.range (V.n / 2+1)).foldl (fun a rk=>
    if v2 V.n a1 a2 t rk then a+((2^(2*rk):Nat):ℚ) / (denF t rk:ℚ)*V.x a1 a2 t rk else a) acc) aQ - aQ):=by
   intro ts;induction ts with | nil=>intro _ _ aL aQ _;simp only[List.foldl_nil,sub_self,mul_zero,az0] | cons t tl iht=>
    intro htL ok0 aL aQ hok';simp only[lfc] at hok' ⊢;have ho:∀ (us:List Nat) (p:Bool×List (Nat×Int)),
     (us.foldl (fun (ok,acc) t' =>(List.range (V.n / 2+1)).foldl (fun (ok',a) rk=>
      if v2 V.n a1 a2 t' rk then
       let den:=vs (vi V.n) (2*(rk:Int) - (t':Int) - 2*eta) ((rk:Int) - eta - (if t' == 2 then 1 else 0))
       (ok' && v7 D den,addK (xKey a1 a2 t' rk) (va D y (2^(2*rk):Nat) den) a) else (ok',a)) (ok,acc)) p).1=true→ p.1=true:=by
     intro us;induction us with | nil=>intro _ h;exact h | cons u us ihu=>
      intro p h;simp only[lfc] at h;have h1:=ihu _ h;have hp:∀ (zs:List Nat) (q:Bool×List (Nat×Int)),
       (zs.foldl (fun (ok',a) rk=>if v2 V.n a1 a2 u rk then
        let den:=vs (vi V.n) (2*(rk:Int) - (u:Int) - 2*eta) ((rk:Int) - eta - (if u== 2 then 1 else 0))
        (ok' && v7 D den,addK (xKey a1 a2 u rk) (va D y (2^(2*rk):Nat) den) a) else (ok',a)) q).1=true→ q.1=true:=by
       intro zs;induction zs with | nil=>intro _ hq;exact hq | cons z zs ihz=>
        intro q hq;simp only[lfc] at hq;by_cases hz:v2 V.n a1 a2 u z=true
        · rw[if_pos hz] at hq;exact (qba .. |>.mp (ihz _ hq)).1
        · rw[if_neg hz] at hq;exact ihz _ hq
      exact hp _ p h1
    have hu:=ho tl _ hok'
    have h1:=hR (List.range (V.n / 2+1)) t (htL t (by simp)) (fun r hr=>by have:=List.mem_range.mp hr;omega) ok0 aL aQ hu
    have h2:=iht (fun t' h' =>htL t' (by simp[h']))
     ((List.range (V.n / 2+1)).foldl (fun (ok',a) rk=>
      if v2 V.n a1 a2 t rk then
       let den:=vs (vi V.n) (2*(rk:Int) - (t:Int) - 2*eta) ((rk:Int) - eta - (if t== 2 then 1 else 0))
       (ok' && v7 D den,addK (xKey a1 a2 t rk) (va D y (2^(2*rk):Nat) den) a) else (ok',a)) (ok0,aL)).1
     ((List.range (V.n / 2+1)).foldl (fun (ok',a) rk=>
      if v2 V.n a1 a2 t rk then
       let den:=vs (vi V.n) (2*(rk:Int) - (t:Int) - 2*eta) ((rk:Int) - eta - (if t== 2 then 1 else 0))
       (ok' && v7 D den,addK (xKey a1 a2 t rk) (va D y (2^(2*rk):Nat) den) a) else (ok',a)) (ok0,aL)).2
     ((List.range (V.n / 2+1)).foldl (fun a rk=>
      if v2 V.n a1 a2 t rk then a+((2^(2*rk):Nat):ℚ) / (denF t rk:ℚ)*V.x a1 a2 t rk else a) aQ)
     hok'
    rw[h2,h1];ring
  have hv:=hT [0,1,2] (by decide) true (addK (pKey a1 a2) (-y*D) L) 0 hok
  simp only[v8,v5,vl,vf V ⟨hm.1,by omega⟩ hg,sub_zero,mul_zero,az0]
  rw[show (v6 (v4 V) _)=v6 (v4 V) (addK (pKey a1 a2) (-y*D) L)+(D:ℚ)*(y:ℚ)*_ from by simpa only[sub_zero] using hv]
  simp only[vl,vf V ⟨hm.1,by omega⟩ hg,eta,denF,Nat.cast_pow,nco,div_eq_mul_inv];push_cast;ring
 | 20=>
  change v7 D 3072=true at hok
  have ha:-2≤ a1∧a1≤5:=by simp only[qbot,beq_iff_eq] at e;omega
  simp only[v7,qba,bne_iff_ne,beq_iff_eq] at hok;have hw:(3072:Int)∣D:=Int.dvd_of_emod_eq_zero hok.2
  have hx:v7 D 1024=true:=by simp only[v7,qba,bne_iff_ne,beq_iff_eq];exact ⟨by decide,Int.emod_eq_zero_of_dvd ((show (1024:Int)∣3072 by decide).trans hw)⟩
  have haa:v7 D 3072=true:=by simp only[v7,qba,bne_iff_ne,beq_iff_eq];exact ⟨by decide,Int.emod_eq_zero_of_dvd hw⟩
  simp only[v8,v5,medB,vl,w2 V 0 a1 ⟨by omega,by omega⟩ ha 2 (by decide)]
  erw[w7 V hn99 D 0 a1 ⟨by omega,by omega⟩ ha y false false]
  simp only[vf V (m:=0) (j:=a1) ⟨by omega,by omega⟩ ha,vm hD haa,vm hD hx,bft,itf,Bool.not_false,Bool.true_or,bat,mul_zero,az0];push_cast;ring
 | 21=>
  change v7 D 6144=true at hok
  have ha:-2≤ a1∧a1≤5:=by simp only[qbot,beq_iff_eq] at e;omega
  simp only[v7,qba,bne_iff_ne,beq_iff_eq] at hok;have hab:(6144:Int)∣D:=Int.dvd_of_emod_eq_zero hok.2
  have hac:v7 D 2048=true:=by simp only[v7,qba,bne_iff_ne,beq_iff_eq];exact ⟨by decide,Int.emod_eq_zero_of_dvd ((show (2048:Int)∣6144 by decide).trans hab)⟩
  have hw:v7 D 3072=true:=by simp only[v7,qba,bne_iff_ne,beq_iff_eq];exact ⟨by decide,Int.emod_eq_zero_of_dvd ((show (3072:Int)∣6144 by decide).trans hab)⟩
  simp only[v8,v5,medB,w4,vl,w2 V 0 a1 ⟨by omega,by omega⟩ ha 2 (by decide),
   w2 V 0 a1 ⟨by omega,by omega⟩ ha 3 (by decide)]
  erw[w7 V hn99 D 0 a1 ⟨by omega,by omega⟩ ha y false false]
  simp only[vf V (m:=0) (j:=a1) ⟨by omega,by omega⟩ ha,vm hD hac,vm hD hw,bft,itf,Bool.not_false,Bool.true_or,bat,mul_zero,az0];push_cast;ring
 | 22 | 23=>
  have ha:-2≤ a1∧a1≤5:=by simp only[qbot,beq_iff_eq] at e;omega
  simp only[v8,v5,vl,w2 V 0 a1 ⟨by omega,by omega⟩ ha 2 (by decide),
   w2 V 0 a1 ⟨by omega,by omega⟩ ha 3 (by decide),
   vf V (m:=0) (j:=a1) ⟨by omega,by omega⟩ ha,mul_zero,az0];push_cast;ring
 | 24=>
  change v7 D 256=true at hok
  have ha:-2≤ a1∧a1≤5:=by simp only[qbot,qba,beq_iff_eq,dq] at e;omega
  simp only[v8,v5,medB,vl]
  erw[w7 V hn99 D (-1) a1 ⟨by omega,by omega⟩ ha y false false]
  simp only[vf V (m:=-1) (j:=a1) ⟨by omega,by omega⟩ ha,vm hD hok,bft,itf,Bool.not_false,Bool.true_or,bat,mul_zero,az0];push_cast;ring
 | 25=>
  change v7 D 512=true at hok
  have ha:-2≤ a1∧a1≤5:=by simp only[qbot,qba,beq_iff_eq,dq] at e;omega
  simp only[v8,v5,medB,w4,vl,w2 V (-1) a1 ⟨by omega,by omega⟩ ha 2 (by decide)]
  erw[w7 V hn99 D (-1) a1 ⟨by omega,by omega⟩ ha y false false]
  simp only[vf V (m:=-1) (j:=a1) ⟨by omega,by omega⟩ ha,vm hD hok,bft,itf,Bool.not_false,Bool.true_or,bat,mul_zero,az0];push_cast;ring
 | 26=>
  have ha:-2≤ a1∧a1≤5:=by simp only[qbot,qba,beq_iff_eq,dq] at e;omega
  simp only[v8,v5,vl,w2 V (-1) a1 ⟨by omega,by omega⟩ ha 2 (by decide),
   vf V (m:=-1) (j:=a1) ⟨by omega,by omega⟩ ha,mul_zero,az0];push_cast;ring
 | 27=>
  change v7 D (if a1== 1 then (64:Int) else 2^(a1.toNat+2))=true at hok
  have ha:1≤ a1∧a1≤5:=by simp only[qba,dq] at e;exact e
  have hml:(((if a1== 1 then (-9:Int) else -1):Int):ℚ) / (((if a1== 1 then (64:Int) else 2^(a1.toNat+2)):Int):ℚ)=-w5 a1:=by
   unfold w5;by_cases h1:a1=1
   · subst h1;norm_num
   · simp[h1];ring
  simp only[v8,v5,vl]
  erw[w7 V hn99 D (-1) a1 ⟨by omega,by omega⟩ ⟨by omega,ha.2⟩ y true false]
  simp only[vf V (m:=-1) (j:=a1) ⟨by omega,by omega⟩ ⟨by omega,ha.2⟩,vm hD hok,itt,lfc,List.foldl_nil,Bool.not_false,Bool.true_or,bat,mul_zero,az0,hml];push_cast;ring
 | 28=>
  have ha:1≤ a1∧a1≤5:=by simp only[qba,dq] at e;exact e
  have hR:∀ (rs:List Nat),(∀ rk∈rs,rk≤ V.n / 2)→∀ (ok0:Bool) (aL:List (Nat×Int)) (aQ:ℚ),
   (rs.foldl (fun (ok',a) rk=>
    if v2 V.n (-1) a1 0 rk then
     let den:=vs (vi V.n) (2*(rk:Int) - a1) (rk:Int)
     (ok' && v7 D den,addK (xKey (-1) a1 0 rk) (va D y (2^(2*rk):Nat) den) a) else (ok',a)) (ok0,aL)).1=true→
   v6 (v4 V) (rs.foldl (fun (ok',a) rk=>
    if v2 V.n (-1) a1 0 rk then
     let den:=vs (vi V.n) (2*(rk:Int) - a1) (rk:Int)
     (ok' && v7 D den,addK (xKey (-1) a1 0 rk) (va D y (2^(2*rk):Nat) den) a) else (ok',a)) (ok0,aL)).2=
   v6 (v4 V) aL+(D:ℚ)*(y:ℚ)*(rs.foldl (fun a rk=>
    if v2 V.n (-1) a1 0 rk then a+((2^(2*rk):Nat):ℚ) / (iComb (2*(rk:Int) - a1) (rk:Int):ℚ)*V.x (-1) a1 0 rk else a) aQ - aQ):=by
   intro rs;induction rs with
   | nil=>intro _ _ _ _ _;simp
   | cons rk tl ih=>
    intro hrs ok0 aL aQ hok';simp only[lfc] at hok' ⊢
    have hh:rk≤ V.n / 2:=hrs rk (by simp)
    have hi:∀ r' ∈tl,r' ≤ V.n / 2:=fun r' hr' =>hrs r' (by simp[hr'])
    split_ifs at hok' ⊢
    · have hl:∀ (zs:List Nat) (b:Bool) (acc:List (Nat×Int)),
       (zs.foldl (fun (ok',a) r' =>if v2 V.n (-1) a1 0 r' then
        let den:=vs (vi V.n) (2*(r':Int) - a1) (r':Int)
        (ok' && v7 D den,addK (xKey (-1) a1 0 r') (va D y (2^(2*r'):Nat) den) a) else (ok',a)) (b,acc)).1=true→ b=true:=by
       intro zs;induction zs with | nil=>intro _ _ h;exact h | cons z zs ihz=>
        intro b acc h;simp only[lfc] at h;split_ifs at h
        · exact (qba .. |>.mp (ihz _ _ h)).1
        · exact ihz _ _ h
      have hae:=(qba .. |>.mp (hl tl _ _ hok')).2;have haf:vs (vi V.n) (2*(rk:Int) - a1) (rk:Int)=iComb (2*(rk:Int) - a1) (rk:Int):=
       w8 V.n _ _ (by omega)
      rw[ih hi _ _ _ hok',vl,wf V ⟨by omega,by omega⟩ ⟨by omega,ha.2⟩ (by decide) (by omega),haf,vm hD (haf ▸ hae),
       s (fun r' =>v2 V.n (-1) a1 0 r' =true) _ tl (aQ+_),s (fun r' =>v2 V.n (-1) a1 0 r' =true) _ tl 0]
      push_cast;ring
    · exact ih hi _ _ _ hok'
  have hv:=hR _ (fun r hr=>by have:=List.mem_range.mp hr;omega) true (addK (pKey (-1) a1) (-y*D) L) 0 hok
  simp only[v8,v5,hv,vl,vf V (m:=-1) (j:=a1) ⟨by omega,by omega⟩ ⟨by omega,ha.2⟩,sub_zero,mul_zero,az0]
  push_cast;ring
 | 29=>
  change v7 D 128=true at hok
  have ha:1≤ a1∧a1≤5:=by simp only[qba,dq] at e;omega
  have hml:(((if a1== 1 then (-36:Int) else -(18+2^(5 - a1.toNat))):Int):ℚ) / (128:ℚ)=-(9 / 64+w5 a1):=by
   rcases ha with ⟨h1,h5⟩;unfold w5;interval_cases a1 <;> norm_num [Int.toNat]
  simp only[v8,v5,vl]
  erw[w7 V hn99 D (-1) a1 ⟨by omega,by omega⟩ ⟨by omega,ha.2⟩ y false false]
  simp only[vf V (m:=-1) (j:=a1) ⟨by omega,by omega⟩ ⟨by omega,ha.2⟩,vm hD hok,bft,itf,Bool.not_false,Bool.true_or,bat,mul_zero,az0]
  rw[show (↑(128:Int):ℚ)=128 by norm_num]
  have hag:(↑D*↑y*(↑(if (a1== 1)=true then (-36:Int) else -(18+2^(5 - a1.toNat))) / 128)*V.p (-1) a1)=↑D*↑y*V.p (-1) a1*((((if a1== 1 then (-36:Int) else -(18+2^(5 - a1.toNat))):Int):ℚ) / 128):=by ring
  rw[hag,hml];ring
 | 30=>
  have ha:1≤ a1∧a1≤5:=by simp only[qba,dq] at e;omega
  simp only[v8,v5,vl,w2 V (-1) a1 ⟨by omega,by omega⟩ ⟨by omega,ha.2⟩ 2 (by decide),
   vf V (m:=-1) (j:=a1) ⟨by omega,by omega⟩ ⟨by omega,ha.2⟩,mul_zero,az0];push_cast;ring
 | 31=>
  change v7 D 64=true at hok
  have ha:1≤ a1∧a1≤5:=by simp only[qba,dq] at e;omega
  simp only[v8,v5,vl]
  erw[w7 V hn99 D (-1) a1 ⟨by omega,by omega⟩ ⟨by omega,ha.2⟩ y false true]
  simp only[vf V (m:=-1) (j:=a1) ⟨by omega,by omega⟩ ⟨by omega,ha.2⟩,vm hD hok,bft,itf,Bool.not_true,Bool.false_or,mul_zero,az0];push_cast;ring
 | 32=>
  change v7 D (medD V.n:Int)=true at hok
  simp only[v8,v5,hS,w2 V 0 1 ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ 2 (by decide),
   qmc,qmn,qsc,qsn,az0,show v4 V 0=1 by simp[v4],
   vf V (by omega:-1≤(0:Int)∧(0:Int)≤2) (by omega:-2≤(1:Int)∧(1:Int)≤5),
   vf V (by omega:-1≤(1:Int)∧(1:Int)≤2) (by omega:-2≤(1:Int)∧(1:Int)≤5),
   vm hD hok,mul_zero,az0];push_cast;ring
 | 33=>
  simp only[v8,v5,hS,qmc,qmn,qsc,qsn,az0,
   show v4 V 1=V.T by simp[v4],
   vf V (by omega:-1≤(1:Int)∧(1:Int)≤2) (by omega:-2≤(2:Int)∧(2:Int)≤5)];push_cast;ring
 | 34=>
  simp only[v8,v5,hS,qmc,qmn,qsc,qsn,az0,
   show v4 V 1=V.T by simp[v4],
   vf V (by omega:-1≤(-1:Int)∧(-1:Int)≤2) (by omega:-2≤(4:Int)∧(4:Int)≤5),
   vf V (by omega:-1≤(1:Int)∧(1:Int)≤2) (by omega:-2≤(4:Int)∧(4:Int)≤5)];push_cast;ring
 | 35=>
  change v7 D (2^(a1.toNat+2))=true at hok
  have ha:2≤ a1∧a1≤4:=by exact (by simpa only[qba,dq] using e)
  have h16:v7 D 16=true:=by
   simp only[v7,qba,bne_iff_ne,beq_iff_eq] at hok ⊢
   have hd:(16:Int)∣2^(a1.toNat+2):=by
    exact_mod_cast Nat.pow_dvd_pow 2 (show 4≤ a1.toNat+2 by omega)
   exact ⟨by decide,Int.emod_eq_zero_of_dvd (hd.trans (Int.dvd_of_emod_eq_zero hok.2))⟩
  simp only[v8,v5,hS];erw[w7 V hn99 D (-1) a1 ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ y true false];simp only[
   qmc,qmn,qsc,qsn,az0,
   show v4 V 1=V.T by simp[v4],
   vf V (m:=-1) (j:=a1) (by omega) ⟨by omega,by omega⟩,
   vf V (m:=1) (j:=a1) (by omega) ⟨by omega,by omega⟩,
   itt,lfc,List.foldl_nil,Bool.not_false,Bool.true_or,bat,vm hD hok,mul_zero,az0]
  by_cases h2:a1=2
  · subst h2;simp only[beq_self_eq_true,itt,vm hD h16];push_cast;ring
  · simp only[show (a1== 2)=false by simp[h2],bft,itf];push_cast;ring
 | 36=>
  change v7 D (mN V.n:Int)=true at hok
  have hs:a1.toNat≤ V.n:=by
   simp only[qba,dq] at e;unfold vr at e;omega
  simp only[v8,v5,hS,qmc,qmn,qsc,qsn,az0,
   wl V (by omega:a1.toNat<100),wl V (by omega:V.n - a1.toNat<100),
   show v4 V 3=V.rho by simp[v4],show v4 V 0=1 by simp[v4],
   vm hD hok,w9 V.n V.n a1.toNat (le_refl _)];push_cast;ring
 | 37=>
  have hs:a1.toNat<100:=by
   simp only[qba,dq] at e;unfold vr at e;omega
  simp only[v8,v5,vl,wl V hs];push_cast;ring
 | 38 | 39 | 40=>
  change v7 D (mN V.n:Int)=true at hok;have hai:∀ (i:Nat),
   v6 (vn V) ([0,1,2].foldl (fun acc t=>(List.range (V.n / 2+1)).foldl (fun a rk=>
    if 1≤ rk && 2*rk+2 - t≤ V.n then
     let cf:=we (vi V.n) V.n t rk i a1.toNat
     if cf== 0 then a else addK (rKey t rk) (va D y (-cf) (mN V.n:Int)) a
    else a) acc) R)=
   v6 (vn V) R - (D:ℚ)*(y:ℚ)*([0,1,2].foldl (fun acc t=>(List.range (V.n / 2+1)).foldl (fun a rk=>
    if 1≤ rk && 2*rk+2 - t≤ V.n then
     a+((vO V.n t rk i a1.toNat:ℚ) / (mN V.n:ℚ))*vu V t rk
    else a) acc) 0):=by
   intro i;have hR:∀ (rs:List Nat) (t:Nat),t≤2→(∀ rk∈rs,rk≤50)→∀ (aR:List (Nat×Int)) (aQ:ℚ),
    v6 (vn V) (rs.foldl (fun a rk=>
     if 1≤ rk && 2*rk+2 - t≤ V.n then
      let cf:=we (vi V.n) V.n t rk i a1.toNat
      if cf== 0 then a else addK (rKey t rk) (va D y (-cf) (mN V.n:Int)) a
     else a) aR)=
    v6 (vn V) aR - (D:ℚ)*(y:ℚ)*(rs.foldl (fun a rk=>
     if 1≤ rk && 2*rk+2 - t≤ V.n then
      a+((vO V.n t rk i a1.toNat:ℚ) / (mN V.n:ℚ))*vu V t rk
     else a) aQ - aQ):=by
    intro rs t ht;induction rs with
    | nil=>intro _ _ _;simp
    | cons rk tl ih=>
     intro hrs aR aQ;simp only[lfc]
     have hh:=hrs rk (by simp);have hi:∀ r' ∈tl,r' ≤50:=fun r' hr' =>hrs r' (by simp[hr'])
     split_ifs with hc hcf
     · simp only[qba,dq] at hc;simp only[beq_iff_eq] at hcf;rw[wP V.n t rk i a1.toNat ht hc.1 hc.2] at hcf;rw[ih hi,s (fun r' =>(1≤ r' && 2*r' +2 - t≤ V.n)=true) _ tl (aQ+_),s (fun r' =>(1≤ r' && 2*r' +2 - t≤ V.n)=true) _ tl 0,hcf];simp
     · simp only[qba,dq] at hc;have hlp:=wP V.n t rk i a1.toNat ht hc.1 hc.2
       have hak:vn V (rKey t rk)=vu V t rk:=by
        unfold vn rKey;rw[show (t*60+rk) / 60=t by omega,show (t*60+rk) % 60=rk by omega]
       rw[ih hi,vl,hak,hlp,vm hD hok,
        s (fun r' =>(1≤ r' && 2*r' +2 - t≤ V.n)=true) _ tl (aQ+_),s (fun r' =>(1≤ r' && 2*r' +2 - t≤ V.n)=true) _ tl 0]
       push_cast;ring
     · exact ih hi aR aQ
   have hT:∀ (ts:List Nat),(∀ t∈ts,t≤2)→∀ (aR:List (Nat×Int)) (aQ:ℚ),
    v6 (vn V) (ts.foldl (fun acc t=>(List.range (V.n / 2+1)).foldl (fun a rk=>
     if 1≤ rk && 2*rk+2 - t≤ V.n then
      let cf:=we (vi V.n) V.n t rk i a1.toNat
      if cf== 0 then a else addK (rKey t rk) (va D y (-cf) (mN V.n:Int)) a
     else a) acc) aR)=
    v6 (vn V) aR - (D:ℚ)*(y:ℚ)*(ts.foldl (fun acc t=>(List.range (V.n / 2+1)).foldl (fun a rk=>
     if 1≤ rk && 2*rk+2 - t≤ V.n then
      a+((vO V.n t rk i a1.toNat:ℚ) / (mN V.n:ℚ))*vu V t rk
     else a) acc) aQ - aQ):=by
    intro ts;induction ts with | nil=>intro _ aR aQ;simp | cons t tl iht=>
     intro htL aR aQ;simp only[lfc]
     have h1:=hR (List.range (V.n / 2+1)) t (htL t (by simp)) (fun r hr=>by have:=List.mem_range.mp hr;omega) aR aQ
     have h2:=iht (fun t' h' =>htL t' (by simp[h']))
      ((List.range (V.n / 2+1)).foldl (fun a rk=>
       if 1≤ rk && 2*rk+2 - t≤ V.n then
        let cf:=we (vi V.n) V.n t rk i a1.toNat
        if cf== 0 then a else addK (rKey t rk) (va D y (-cf) (mN V.n:Int)) a
       else a) aR)
      ((List.range (V.n / 2+1)).foldl (fun a rk=>
       if 1≤ rk && 2*rk+2 - t≤ V.n then
        a+((vO V.n t rk i a1.toNat:ℚ) / (mN V.n:ℚ))*vu V t rk
       else a) aQ)
     rw[h2,h1];ring
   simpa only[sub_zero] using hT [0,1,2] (by decide) R 0
  simp only[v8,v5]
  first | (rw[hai 0];ring) | (rw[hai 1];ring) | (rw[hai 2];ring)
 | 41=>
  change v7 D (mN V.n:Int)=true at hok
  simp only[v8,v5,vl,show v4 V 0=1 by simp[v4],
   vm hD hok,w9 V.n (V.n - 1) (a1.toNat - 2) (by omega)];push_cast;ring
 | 42=>
  change v7 D (mN V.n:Int)=true at hok
  simp only[v8,v5,show v4 V 0=1 by simp[v4]];by_cases h1:a1.toNat - 2≥1
  · simp only[h1,itt,vl,show v4 V 0=1 by simp[v4],
     vm hD hok,w9 V.n (V.n - 1) (a1.toNat - 2 - 1) (by omega)];push_cast;ring
  · simp only[h1,itf];push_cast;ring
 | 43=>
  change v7 D (mN V.n:Int)=true at hok
  have hs:a1.toNat<100:=by
   simp only[qba,dq] at e;unfold vr at e;omega
  simp only[v8,v5,hS,qmc,qmn,qsc,qsn,az0,
   wl V hs,wl V (by omega:a1.toNat - 1<100),show v4 V 0=1 by simp[v4],
   vm hD hok,w9 V.n (V.n - 1) (a1.toNat - 2) (by omega)];push_cast;ring
 | 44=>
  change v7 D (mN V.n:Int)=true at hok
  have hs:a1.toNat<100:=by
   simp only[qba,dq] at e;unfold vr at e;omega
  simp only[v8,v5,vl,wu V (by omega:a1.toNat - 1<100),
   vm hD hok,w9 V.n (V.n - 1) (a1.toNat - 2) (by omega)];push_cast;ring
 | 45=>
  change v7 D (vK (vi V.n) (V.n - 2) (a1.toNat - 1):Int)=true at hok
  have hk:a1.toNat<100:=by simp only[qba,dq] at e;omega
  have hch:vK (vi V.n) (V.n - 2) (a1.toNat - 1)=Nat.choose (V.n - 2) (a1.toNat - 1):=
   w9 V.n (V.n - 2) (a1.toNat - 1) (by omega)
  have hR:∀ (rs:List Nat),(∀ rk∈rs,rk≤50)→∀ (aR:List (Nat×Int)) (aQ:ℚ),
   v6 (vn V) (rs.foldl (fun a rk=>
    if 1≤ rk && 2*rk+2≤ V.n then
     let top:Int:=(2^(2*rk):Nat)*vs (vi V.n) ((V.n:Int) - 2 - 2*(rk:Int)) ((a1.toNat:Int) - 1 - (rk:Int))
     if top== 0 then a else addK (rKey 0 rk) (va D y (-top) (vK (vi V.n) (V.n - 2) (a1.toNat - 1))) a
    else a) aR)=
   v6 (vn V) aR - (D:ℚ)*(y:ℚ)*(rs.foldl (fun a rk=>
    if 1≤ rk && 2*rk+2≤ V.n then a+vT V.n a1.toNat rk 1*vu V 0 rk else a) aQ - aQ):=by
   intro rs;induction rs with
   | nil=>intro _ _ _;simp
   | cons rk tl ih=>
    intro hrs aR aQ;simp only[lfc]
    have hh:=hrs rk (by simp);have hi:∀ r' ∈tl,r' ≤50:=fun r' hr' =>hrs r' (by simp[hr'])
    split_ifs with hc ht0
    · simp only[qba,dq] at hc;simp only[beq_iff_eq] at ht0
      rw[w8 V.n _ _ (by omega)] at ht0;rw[ih hi,s (fun r' =>(1≤ r' && 2*r' +2≤ V.n)=true) _ tl (aQ+_),s (fun r' =>(1≤ r' && 2*r' +2≤ V.n)=true) _ tl 0]
      have ham:iComb ((V.n:Int) - 2 - 2*(rk:Int)) ((a1.toNat:Int) - 1 - (rk:Int))=0:=by
       have han:(2^(2*rk):Int)≠0:=by positivity
       exact_mod_cast (mul_eq_zero.mp ht0).resolve_left han
      have:vT V.n a1.toNat rk 1=0:=by
       unfold vT;dsimp only;rw[ham];simp
      rw[this];simp
    · simp only[qba,dq] at hc
      have hak:vn V (rKey 0 rk)=vu V 0 rk:=by
       unfold vn rKey;rw[show (0*60+rk) / 60=0 by omega,show (0*60+rk) % 60=rk by omega]
      have hao:Nat.choose (V.n - 2) (a1.toNat - 1)≠0:=by
       simp only[v7,qba,bne_iff_ne,beq_iff_eq] at hok;rw[hch] at hok;exact_mod_cast hok.1
      have hap:v7 D (Nat.choose (V.n - 2) (a1.toNat - 1):Int)=true:=hch ▸ hok
      rw[ih hi,vl,hak,w8 V.n _ _ (by omega),hch,vm hD hap,
       s (fun r' =>(1≤ r' && 2*r' +2≤ V.n)=true) _ tl (aQ+_),s (fun r' =>(1≤ r' && 2*r' +2≤ V.n)=true) _ tl 0]
      unfold vT;simp only[show (Nat.choose (V.n - 2) (a1.toNat - 1)== 0)=false by simp[hao],bft,itf];push_cast;ring
    · exact ih hi aR aQ
  have hv:=hR (List.range (V.n / 2+1)) (fun r hr=>by have:=List.mem_range.mp hr;omega) R 0
  simp only[v8,v5,hS,qmc,qmn,qsc,qsn,az0,
   wu V hk,wu V (by omega:V.n - a1.toNat<100),show v4 V 0=1 by simp[v4]];rw[hv];push_cast;ring
 | 46=>
  change v7 D (vK (vi V.n) (V.n - 2) (a1.toNat - 1):Int)=true at hok
  have hk:a1.toNat<100:=by
   simp only[qba,dq] at e;unfold vk at e;omega
  have hch:vK (vi V.n) (V.n - 2) (a1.toNat - 1)=Nat.choose (V.n - 2) (a1.toNat - 1):=
   w9 V.n (V.n - 2) (a1.toNat - 1) (by omega)
  have hR:∀ (rs:List Nat),(∀ rk∈rs,rk≤50)→∀ (aR:List (Nat×Int)) (aQ:ℚ),
   v6 (vn V) (rs.foldl (fun a rk=>
    if 1≤ rk && 2*rk+2≤ V.n then
     let top:Int:=(rk:Int)*(2^(2*rk):Nat)*vs (vi V.n) ((V.n:Int) - 2 - 2*(rk:Int)) ((a1.toNat:Int) - 1 - (rk:Int))
     if top== 0 then a else addK (rKey 0 rk) (va D y top (vK (vi V.n) (V.n - 2) (a1.toNat - 1))) a
    else a) aR)=
   v6 (vn V) aR+(D:ℚ)*(y:ℚ)*(rs.foldl (fun a rk=>
    if 1≤ rk && 2*rk+2≤ V.n then a+vT V.n a1.toNat rk rk*vu V 0 rk else a) aQ - aQ):=by
   intro rs;induction rs with
   | nil=>intro _ _ _;simp
   | cons rk tl ih=>
    intro hrs aR aQ;simp only[lfc]
    have hh:=hrs rk (by simp);have hi:∀ r' ∈tl,r' ≤50:=fun r' hr' =>hrs r' (by simp[hr'])
    split_ifs with hc ht0
    · simp only[qba,dq] at hc;simp only[beq_iff_eq] at ht0
      rw[w8 V.n _ _ (by omega)] at ht0;rw[ih hi,s (fun r' =>(1≤ r' && 2*r' +2≤ V.n)=true) _ tl (aQ+_),s (fun r' =>(1≤ r' && 2*r' +2≤ V.n)=true) _ tl 0]
      have ham:iComb ((V.n:Int) - 2 - 2*(rk:Int)) ((a1.toNat:Int) - 1 - (rk:Int))=0:=by
       have han:(rk:Int)*(2^(2*rk):Int)≠0:=mul_ne_zero (by exact_mod_cast (show rk≠0 by omega)) (by positivity)
       exact_mod_cast (mul_eq_zero.mp ht0).resolve_left han
      have:vT V.n a1.toNat rk rk=0:=by
       unfold vT;dsimp only;rw[ham];simp
      rw[this];simp
    · simp only[qba,dq] at hc
      have hak:vn V (rKey 0 rk)=vu V 0 rk:=by
       unfold vn rKey;rw[show (0*60+rk) / 60=0 by omega,show (0*60+rk) % 60=rk by omega]
      have hao:Nat.choose (V.n - 2) (a1.toNat - 1)≠0:=by
       simp only[v7,qba,bne_iff_ne,beq_iff_eq] at hok;rw[hch] at hok;exact_mod_cast hok.1
      have hap:v7 D (Nat.choose (V.n - 2) (a1.toNat - 1):Int)=true:=hch ▸ hok
      rw[ih hi,vl,hak,w8 V.n _ _ (by omega),hch,vm hD hap,
       s (fun r' =>(1≤ r' && 2*r' +2≤ V.n)=true) _ tl (aQ+_),s (fun r' =>(1≤ r' && 2*r' +2≤ V.n)=true) _ tl 0]
      unfold vT;simp only[show (Nat.choose (V.n - 2) (a1.toNat - 1)== 0)=false by simp[hao],bft,itf];push_cast;ring
    · exact ih hi aR aQ
  have hv:=hR (List.range (V.n / 2+1)) (fun r hr=>by have:=List.mem_range.mp hr;omega) R 0
  simp only[v8,v5,hS,qmc,qmn,qsc,qsn,az0,
   wu V (by omega:a1.toNat - 1<100),wu V hk];rw[hv];push_cast;ring
 | 47=>
  change v7 D 6=true at hok
  simp only[v8,v5,l,vl,show v4 V 2=V.H by simp[v4],vm hD hok];push_cast;ring
 | 48=>
  simp only[v8,v5,hS,qmc,qmn,qsc,qsn,az0,
   show v4 V 2=V.H by simp[v4],show v4 V 0=1 by simp[v4]];push_cast;ring
 | tid+49=>simp at hok
lemma zaa (V:MedVars) (D:Int) (L R:List (Nat×Int))
 (hok:(wz V.n D L R).1=true) :
 v6 (v4 V) (wz V.n D L R).2=v6 (v4 V) L+v6 (vn V) R:=by
 have b:∀ c∈vo,-1≤ c.1∧c.1≤2∧-2≤ c.2∧c.2≤5:=by decide
 have e:∀ c∈vA,-1≤ c.1∧c.1≤0∧-2≤ c.2∧c.2≤5:=by decide
 let stepFn:=fun (p:Bool×List (Nat×Int)) (kw:Nat×Int)=>
  let t:=kw.1 / 60;let rk:=kw.1 % 60
  if rk== 1 then (p.1 && t≤2 && kw.2.emod 4== 0,(vo.filter (·.1== (t:Int))).foldl (fun a' c=>addK (pKey c.1 c.2) (kw.2.ediv 4) a') p.2)
  else (p.1 && t≤2 && rk≤50,(vA.filter fun c=>v2 V.n c.1 c.2 t rk).foldl (fun a' c=>addK (xKey c.1 c.2 t rk) kw.2 a') p.2)
 have f:∀ (rs:List (Nat×Int)) (p:Bool×List (Nat×Int)),(rs.foldl stepFn p).1=true→ p.1=true:=by
  intro rs;induction rs with | nil=>intro _ h;exact h | cons kw tl ih=>
   intro p h;simp only[lfc] at h;have h1:=ih _ h;dsimp only[stepFn] at h1;split_ifs at h1 <;> simp only[qba] at h1 <;> exact h1.1.1
 have aux:∀ (rs:List (Nat×Int)) (ok0:Bool) (acc:List (Nat×Int)),
  (rs.foldl stepFn (ok0,acc)).1=true→
  v6 (v4 V) (rs.foldl stepFn (ok0,acc)).2=v6 (v4 V) acc+v6 (vn V) rs:=by
  intro rs;induction rs with | nil=>intro _ _ _;simp[v6] | cons kw tl ih=>
   intro ok0 acc h;rcases kw with ⟨tk,w⟩;simp only[lfc] at h ⊢;have h1:=f tl _ h;by_cases r:tk % 60=1
   · have g:stepFn (ok0,acc) (tk,w)=(ok0 && decide (tk / 60≤2) && (w.emod 4== 0),(vo.filter (·.1== ((tk / 60:Nat):Int))).foldl (fun a' c=>addK (pKey c.1 c.2) (w.ediv 4) a') acc):=by
      dsimp only[stepFn];simp[r]
     rw[g] at h h1 ⊢;rw[ih _ _ h];simp only[qba,beq_iff_eq,dq] at h1;have j:(4:Int)*w.ediv 4=w:=Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h1.2)
     have k:(w.ediv 4:ℚ)=(w:ℚ) / 4:=by
      have:(4:ℚ)*(w.ediv 4:ℚ)=(w:ℚ):=by exact_mod_cast j
      linarith
     rw[w3];have hf:∀ (cs:List (Int×Int)),(∀ c∈cs,-1≤ c.1∧c.1≤2∧-2≤ c.2∧c.2≤5)→
      (cs.map fun c=>(w.ediv 4:ℚ)*v4 V (pKey c.1 c.2)).sum=
      (w:ℚ)*((1 / 4:ℚ)*(cs.map fun c=>V.p c.1 c.2).sum):=fun cs hcs=>by
      induction cs with | nil=>simp | cons c ctl ihc=>
       have hc:=hcs c (by simp)
       simp only[qmc,qsc,vf V ⟨hc.1,hc.2.1⟩ ⟨hc.2.2.1,hc.2.2.2⟩,
        ihc (fun d hd=>hcs d (by simp[hd]))];rw[k];ring
     have l:∀ c∈vo.filter (·.1== ((tk / 60:Nat):Int)),c∈vo:=fun c hc=>(List.mem_filter.mp hc).1
     have m:=hf _ (fun c hc=>b c (l c hc))
     rw[show v6 (vn V) ((tk,w) :: tl)=(w:ℚ)*vn V tk+v6 (vn V) tl by simp[v6]]
     rw[show vn V tk=(1 / 4:ℚ)*((vo.filter (·.1== ((tk / 60:Nat):Int))).map fun c=>V.p c.1 c.2).sum by
      simp only[vn,vu,show (tk % 60== 1)=true by simp[r],itt];clear m
      have o:∀ (cs:List (Int×Int)) (init:ℚ),cs.foldl (fun acc c=>acc+V.p c.1 c.2) init=init+(cs.map fun c=>V.p c.1 c.2).sum:=fun cs=>by
       induction cs with | nil=>intro init;simp | cons _ _ ih=>intro init;simp only[lfc,qmc,qsc];rw[ih];ring
      simpa using congrArg ((1 / 4:ℚ)*·) (o _ 0)]
     rw[m];ring
   · have g:stepFn (ok0,acc) (tk,w)=(ok0 && decide (tk / 60≤2) && decide (tk % 60≤50),(vA.filter fun c=>v2 V.n c.1 c.2 (tk / 60) (tk % 60)).foldl (fun a' c=>addK (xKey c.1 c.2 (tk / 60) (tk % 60)) w a') acc):=by
      dsimp only[stepFn];simp[r]
     rw[g] at h h1 ⊢;rw[ih _ _ h];simp only[qba,dq] at h1;rw[w3];have hf:∀ (cs:List (Int×Int)),(∀ c∈cs,-1≤ c.1∧c.1≤0∧-2≤ c.2∧c.2≤5)→
      (cs.map fun c=>(w:ℚ)*v4 V (xKey c.1 c.2 (tk / 60) (tk % 60))).sum=
      (w:ℚ)*(cs.map fun c=>V.x c.1 c.2 (tk / 60) (tk % 60)).sum:=fun cs hcs=>by
      induction cs with | nil=>simp | cons c ctl ihc=>
       have hc:=hcs c (by simp)
       simp only[qmc,qsc,wf V ⟨hc.1,hc.2.1⟩ ⟨hc.2.2.1,hc.2.2.2⟩ h1.1.2 h1.2,
        ihc (fun d hd=>hcs d (by simp[hd]))];ring
     have q:∀ c∈vA.filter (fun c=>v2 V.n c.1 c.2 (tk / 60) (tk % 60)),c∈vA:=fun c hc=>(List.mem_filter.mp hc).1;have m:=hf _ (fun c hc=>e c (q c hc))
     rw[show v6 (vn V) ((tk,w) :: tl)=(w:ℚ)*vn V tk+v6 (vn V) tl by simp[v6]]
     rw[show vn V tk=((vA.filter fun c=>v2 V.n c.1 c.2 (tk / 60) (tk % 60)).map fun c=>V.x c.1 c.2 (tk / 60) (tk % 60)).sum by
      simp only[vn,vu,show (tk % 60== 1)=false by simp[r],bft,itf]
      have o:∀ (cs:List (Int×Int)) (init:ℚ),cs.foldl (fun acc c=>if v2 V.n c.1 c.2 (tk / 60) (tk % 60) then acc+V.x c.1 c.2 (tk / 60) (tk % 60) else acc) init=init+((cs.filter fun c=>v2 V.n c.1 c.2 (tk / 60) (tk % 60)).map fun c=>V.x c.1 c.2 (tk / 60) (tk % 60)).sum:=fun cs=>by
       induction cs with | nil=>intro init;simp | cons c ctl ih=>
        intro init;simp only[lfc,List.filter_cons];by_cases hc:v2 V.n c.1 c.2 (tk / 60) (tk % 60)=true
        · simp only[hc,itt,qmc,qsc];rw[ih];ring
        · simp only[hc,bft,itf];exact ih init
      simpa using o vA 0]
     rw[m];ring
 exact aux R true L hok
lemma wY {V:MedVars} (hF:mF V) (k:Nat) (hk:k≠0) :
 0≤ v4 V k∧(k≠2→ k≠3→ v4 V k≤1)∧
 (k=2→ V.n≤14→ v4 V k≤1)∧
 (k=3→ v4 V k≤((mN V.n - 1:Nat):ℚ) / (mN V.n:ℚ)):=by
 rcases hF with ⟨hp,hT,hH,hx,hrho,hU,_,_,hq,_,_⟩;unfold v4
 by_cases h1:k=1;· subst h1;exact ⟨hT.1,fun _ _ => hT.2,fun h=>absurd h (by decide),fun h=>absurd h (by decide)⟩
 by_cases h2:k=2;· subst h2;exact ⟨hH.1,fun h=>absurd rfl h,fun _ hn=>hH.2 hn,fun h=>absurd h (by decide)⟩
 by_cases h3:k=3;· subst h3;exact ⟨hrho.1,fun _ h=>absurd rfl h,fun h=>absurd h (by decide),fun _ => hrho.2⟩
 simp only[beq_iff_eq,hk,h1,h2,h3,itf];split_ifs
 · exact ⟨(hp _ _).1,fun _ _ => (hp _ _).2,fun h=>h.elim,fun h=>h.elim⟩
 · exact ⟨(hU _).1,fun _ _ => (hU _).2,fun h=>h.elim,fun h=>h.elim⟩
 · exact ⟨(hq _).1,fun _ _ => (hq _).2,fun h=>h.elim,fun h=>h.elim⟩
 · exact ⟨(hx _ _ _ _).1,fun _ _ => (hx _ _ _ _).2,fun h=>h.elim,fun h=>h.elim⟩
def vQ (n:Nat) (p:Bool×Int) (kv:Nat×Int):Bool×Int:=
 let tN:Int:=mN n
 if kv.1== 0 then (p.1,p.2+kv.2)
 else if 0≤ kv.2 then (p.1,p.2)
 else if kv.1== 2 then (p.1 && n≤14,p.2+kv.2)
 else if kv.1== 3 then (p.1 && tN != 0 && kv.2.emod tN== 0,p.2+kv.2.ediv tN*(tN - 1))
 else (p.1,p.2+kv.2)
lemma zad {V:MedVars} (hF:mF V) (D:Int) (L:List (Nat×Int))
 (hok:(ws V.n D L).1=true) :
 ((ws V.n D L).2:ℚ)≤ v6 (v4 V) L:=by
 let tN:Int:=mN V.n
 have a:∀ (rs:List (Nat×Int)) (p:Bool×Int),(rs.foldl (vQ V.n) p).1=true→ p.1=true:=by
  intro rs;induction rs with | nil=>intro _ h;exact h | cons kv tl ih=>
   intro p h;simp only[lfc] at h;have h1:=ih _ h;dsimp only[vQ] at h1;split_ifs at h1
   · exact h1
   · exact h1
   · exact (qba .. |>.mp h1).1
   · exact (qba .. |>.mp (qba .. |>.mp h1).1).1
   · exact h1
 have aux:∀ (rs:List (Nat×Int)) (ok0:Bool) (s:Int),
  (rs.foldl (vQ V.n) (ok0,s)).1=true→
  ((rs.foldl (vQ V.n) (ok0,s)).2:ℚ)≤(s:ℚ)+v6 (v4 V) rs:=by
  intro rs;induction rs with | nil=>intro _ _ _;simp[v6] | cons kv tl ih=>
   intro ok0 s h;rcases kv with ⟨k,v⟩;simp only[lfc] at h ⊢;have h1:=a tl _ h;simp only[v6,qmc,qsc];by_cases u:k=0
   · subst u;have b:v4 V 0=1:=rfl;have c:vQ V.n (ok0,s) (0,v)=(ok0,s+v):=rfl;rw[c] at h ⊢;have d:=ih _ _ h;unfold v6 at d;rw[b,mul_one];rw[Int.cast_add] at d;linarith
   have e:(k== 0)=false:=by simp[u]
   have hb:=wY hF k u;by_cases hv:0≤ v
   · have c:vQ V.n (ok0,s) (k,v)=(ok0,s):=by dsimp only[vQ];simp[e,hv]
     rw[c] at h ⊢;have d:=ih _ _ h
     unfold v6 at d;have hm0:0≤(v:ℚ)*v4 V k:=mul_nonneg (by exact_mod_cast hv) hb.1;linarith
   · have f:(v:ℚ)≤0:=by exact_mod_cast (show v≤0 by omega)
     by_cases w:k=2
     · subst w
       have c:vQ V.n (ok0,s) (2,v)=(ok0 && decide (V.n≤14),s+v):=by dsimp only[vQ];simp[hv]
       rw[c] at h h1 ⊢;have d:=ih _ _ h;simp only[qba,dq] at h1;have hm2:=mul_le_mul_of_nonpos_left (hb.2.2.1 rfl h1.2) f;unfold v6 at d;rw[Int.cast_add] at d;linarith
     · have g:(k== 2)=false:=by simp[w]
       by_cases x:k=3
       · subst x
         have c:vQ V.n (ok0,s) (3,v)=(ok0 && (tN != 0) && (v.emod tN== 0),s+v.ediv tN*(tN - 1)):=by dsimp only[vQ,tN];simp[hv]
         rw[c] at h h1 ⊢;have d:=ih _ _ h;simp only[qba,bne_iff_ne,beq_iff_eq] at h1;have j:tN*v.ediv tN=v:=Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h1.2)
         have l:0< mN V.n:=Nat.pow_pos (by decide)
         have m:(v.ediv tN:ℚ)=(v:ℚ) / (mN V.n:ℚ):=by
          have hq:(mN V.n:ℚ)*(v.ediv tN:ℚ)=(v:ℚ):=by exact_mod_cast j
          have o:(mN V.n:ℚ)≠0:=by positivity
          field_simp[o];linarith
         have q:((tN - 1:Int):ℚ)=((mN V.n - 1:Nat):ℚ):=by
          dsimp only[tN];rw[Int.cast_sub,Int.cast_natCast,Int.cast_one,Nat.cast_sub l,Nat.cast_one]
         have r:((v.ediv tN*(tN - 1):Int):ℚ)=(v:ℚ)*(((mN V.n - 1:Nat):ℚ) / (mN V.n:ℚ)):=by
          rw[Int.cast_mul,m,q];ring
         have hm3:=mul_le_mul_of_nonpos_left (hb.2.2.2 rfl) f;unfold v6 at d;rw[Int.cast_add,r] at d;linarith
       · have t:(k== 3)=false:=by simp[x]
         have c:vQ V.n (ok0,s) (k,v)=(ok0,s+v):=by dsimp only[vQ];simp[e,hv,g,t]
         rw[c] at h ⊢;have d:=ih _ _ h;have hm4:=mul_le_mul_of_nonpos_left (hb.2.1 w x) f;unfold v6 at d;rw[Int.cast_add] at d;linarith
 have h:=aux L true 0 hok;change ((ws V.n D L).2:ℚ)≤(0:ℚ)+v6 (v4 V) L at h;linarith
set_option maxHeartbeats 800000 in
lemma zae {V:MedVars} (hF:mF V) (C:cD) (D:Int)
 (hDpos:0< D) (hok2n:v7 D (2*(C.n:Int))=true)
 (hn:V.n=C.n) (hn2:2≤ C.n) (hn99:C.n≤99) (hu:V.uWin=C.uWin)
 (hrows:∀ r∈C.rows,vw C.n C.hFix C.uWin r=true) :
 ((List.range (vr C.n+1 - vk C.n C.uWin)).map fun ds=>
  let s:=vk C.n C.uWin+ds
  let mz:=vt C.rows C.n (vk C.n C.uWin) s
  if mz== 0 then (0:ℚ) else (va D mz 1 (2*C.n):ℚ)*V.U s).sum≤
 (D:ℚ)*(C.rows.map fun r=>(r.2.2.2:ℚ)*v8 V r.1 r.2.1).sum:=by
 let aLo:=vk C.n C.uWin
 let bHi:=vr C.n
 have j:D≠0:=by omega
 have l:(0:ℚ)≤(D:ℚ):=by positivity
 have m:(0:ℚ)<2*(C.n:ℚ):=by positivity
 have o:∀ s x y,0≤ V.Z s x y:=hF.2.2.2.2.2.2.1;have w:∀ s x,0≤ V.v s x:=hF.2.2.2.2.2.2.2.1;have ha:∀ s,aLo≤ s→ s≤ bHi→
  ((zL C.n s).map fun p=>V.Z s p.1 p.2).sum≤ V.U s:=by
  intro s hs1 hs2
  have hf:vw V.n V.hFix V.uWin (37,(s:Int),0,0)=true:=by
   rw[hn,hu];unfold vw;dsimp only;simp only[vd,qbot,dq,qba,beq_self_eq_true,and_true,Int.toNat_natCast];exact ⟨oR (le_refl 0),hs1,hs2⟩
  have hg:=hF.2.2.2.2.2.2.2.2.2.2 37 (s:Int) 0 hf
  rw[if_neg (by decide:¬ vd 37=true)] at hg;change (zL V.n (s:Int).toNat).foldl (fun acc p=>acc+(1:ℚ)*V.Z (s:Int).toNat p.1 p.2) 0 - V.U (s:Int).toNat≤0 at hg;rw[hn,Int.toNat_natCast] at hg;have hi:∀ (L:List (Nat×Nat)) (init:ℚ),
   L.foldl (fun acc p=>acc+(1:ℚ)*V.Z s p.1 p.2) init=init+(L.map fun p=>V.Z s p.1 p.2).sum:=by
   intro L;induction L with
   | nil=>intro init;simp
   | cons p tl ih=>
    intro init;simp only[lfc,qmc,qsc];rw[ih];ring
  have hj:=hi (zL C.n s) 0;simp only[za0] at hj;linarith
 have ho:∀ s,aLo< s→ s≤ bHi→∀ x∈xV C.n s,
  (C.n:ℚ)*V.v s x≤((zL C.n s).map fun p=>
   if p.1== x then ((C.n - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0):Nat):ℚ)*V.Z s p.1 p.2 else 0).sum:=by
  intro s hs1 hs2 x hx
  have h0:=hF.2.2.2.2.2.2.2.2.2.1 s (by rwa [hn,hu]) (by rwa [hn]) x (by rwa [hn])
  rw[hn] at h0;have hi:∀ (L:List (Nat×Nat)) (init:ℚ),
   L.foldl (fun acc p=>if p.1== x then acc+((C.n - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0):Nat):ℚ)*V.Z s p.1 p.2 else acc) init=
   init+(L.map fun p=>if p.1== x then ((C.n - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0):Nat):ℚ)*V.Z s p.1 p.2 else 0).sum:=by
   intro L;induction L with | nil=>intro _;simp | cons p tl ih=>
    intro init;simp only[lfc,qmc,qsc];split_ifs <;> rw[ih] <;> ring
  rw[hi _ 0,za0] at h0;exact h0
 have ht:∀ s,aLo≤ s→ s≤ bHi→
  ((vt C.rows C.n aLo s:Int):ℚ) / (2*(C.n:ℚ))*V.U s≤
  ((zL C.n s).map fun p=>
   let (a0,a1,a2,bx,by_,cz,p40,p31,p30):=vS C.rows s
   ((a0*((p.1*(p.1 - 1) / 2:Nat):Int)+a1*((p.1:Int)*(p.2:Int))+
    a2*((p.2*(p.2 - 1) / 2:Nat):Int)+bx*(p.1:Int)+by_*(p.2:Int)+cz+
    (if (s== 5 || s== 6) && p.1≥4 then p40 else 0)+
    (if s== 5 && p.1≥3 && p.2≥1 then p31 else 0)+
    (if s== 4 && p.1≥3 then p30 else 0):Int):ℚ)*V.Z s p.1 p.2).sum+
  ((xV C.n s).map fun x=>(vB C.rows C.n s x:ℚ)*V.v s x).sum:=by
  intro s hs1 hs2
  have hw:s≤ C.n:=by dsimp[bHi,vr] at hs2;omega
  have hy:∀ p∈zL C.n s,w1 C.n s p.1 p.2=true:=by
   intro p hp;unfold zL at hp;dsimp only at hp;by_cases h0:(s - 2== 0)=true
   · rw[if_pos h0] at hp;simp only[List.mem_singleton] at hp;subst hp;unfold w1;simp[h0]
   · rw[if_neg h0] at hp
     rcases List.mem_flatMap.mp hp with ⟨x,hx,hp2⟩;rcases List.mem_map.mp hp2 with ⟨dy,hdy,rfl⟩;have hx':=List.mem_range.mp hx;have hdy':=List.mem_range.mp hdy;unfold w1;dsimp only;rw[if_neg h0];simp only[qba,qbot,dq];by_cases hx0:x=0 <;> simp only[hx0,beq_self_eq_true,itt,beq_iff_eq,itf] at hdy' ⊢ <;> omega
  have hab:vt C.rows C.n aLo s≤0:=(wO C.rows C.n aLo s 1 0 hw (by
   unfold w1;dsimp only;split_ifs with h0
   · decide
   · simp;omega)).2
  have hac:((vt C.rows C.n aLo s:Int):ℚ) / (2*(C.n:ℚ))≤0:=
   div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hab) (le_of_lt m)
  have had:=mul_le_mul_of_nonpos_left (ha s hs1 hs2) hac;have hae:0≤((xV C.n s).map fun x=>
   if aLo< s then
    ((vg C.rows C.n s x:Int):ℚ) / (C.n:ℚ)*
    (((zL C.n s).map fun p=>
     if p.1== x then ((C.n - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0):Nat):ℚ)*V.Z s p.1 p.2 else 0).sum -
     (C.n:ℚ)*V.v s x)
   else 0).sum:=by
   refine List.sum_nonneg fun z hz=>?_;rcases List.mem_map.mp hz with ⟨x,hx,rfl⟩;by_cases hlt:aLo< s
   · rw[if_pos hlt]
     have haf:0≤ vg C.rows C.n s x:=by
      unfold vg;by_cases hc:vB C.rows C.n s x<0 <;> simp only[hc,itt,itf] <;> omega
     exact mul_nonneg (div_nonneg (by exact_mod_cast haf) (by positivity)) (sub_nonneg.mpr (ho s hlt hs2 x hx))
   · rw[if_neg hlt]
  have hag:¬ aLo< s→∀ x,vB C.rows C.n s x=0:=by
   intro hau x;have aux:∀ (rs:List (Nat×Int×Int×Int)) (init:Int),
    (∀ r∈rs,vw C.n C.hFix C.uWin r=true)→
    rs.foldl (fun acc (tid,a1r,_,y)=>
     if tid== 43 && a1r.toNat== s then acc+y
     else if tid== 44 && a1r.toNat== s then acc - (C.n*x:Nat)*y
     else acc) init=init:=by
    intro rs;induction rs with | nil=>intro _ _;rfl | cons r tl ih=>
     intro init hrs;rcases r with ⟨tid,a1r,a2r,y⟩
     have hf:=hrs (tid,a1r,a2r,y) (by simp)
     simp only[lfc]
     have h43:(tid== 43 && a1r.toNat== s)=false:=by
      by_contra hc;simp only[Bool.not_eq_false,qba,beq_iff_eq] at hc
      unfold vw at hf;simp[hc.1,hc.2] at hf;dsimp[aLo] at hau;omega
     have h44:(tid== 44 && a1r.toNat== s)=false:=by
      by_contra hc;simp only[Bool.not_eq_false,qba,beq_iff_eq] at hc
      unfold vw at hf;simp[hc.1,hc.2] at hf;dsimp[aLo] at hau;omega
     simp only[h43,h44,bft,itf]
     exact ih init (fun q hq=>hrs q (by simp[hq]))
   exact aux C.rows 0 hrows
  have haj:((zL C.n s).map fun p=>
   ((vt C.rows C.n aLo s:Int):ℚ) / (2*(C.n:ℚ))*V.Z s p.1 p.2).sum≤
   ((zL C.n s).map fun p=>((wk C.rows C.n aLo s p.1 p.2:Int):ℚ) / (2*(C.n:ℚ))*V.Z s p.1 p.2).sum:=by
   have aux:∀ (ps:List (Nat×Nat)),(∀ p∈ps,w1 C.n s p.1 p.2=true)→
    (ps.map fun p=>((vt C.rows C.n aLo s:Int):ℚ) / (2*(C.n:ℚ))*V.Z s p.1 p.2).sum≤
    (ps.map fun p=>((wk C.rows C.n aLo s p.1 p.2:Int):ℚ) / (2*(C.n:ℚ))*V.Z s p.1 p.2).sum:=by
    intro ps;induction ps with | nil=>intro _;simp | cons p tl ih=>
     intro hp;simp only[qmc,qsc]
     have hm:=(wO C.rows C.n aLo s p.1 p.2 hw (hp p (by simp))).1
     exact add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hm) (le_of_lt m)) (o _ _ _))
      (ih fun q hq=>hp q (by simp[hq]))
   exact aux _ hy
  have hak:((vt C.rows C.n aLo s:Int):ℚ) / (2*(C.n:ℚ))*V.U s≤
   ((zL C.n s).map fun p=>((vt C.rows C.n aLo s:Int):ℚ) / (2*(C.n:ℚ))*V.Z s p.1 p.2).sum:=by
   have hm:((vt C.rows C.n aLo s:Int):ℚ) / (2*(C.n:ℚ))*((zL C.n s).map fun p=>V.Z s p.1 p.2).sum=
    ((zL C.rows.length |> fun _ => zL C.n s).map fun p=>((vt C.rows C.n aLo s:Int):ℚ) / (2*(C.n:ℚ))*V.Z s p.1 p.2).sum:=by
    induction (zL C.n s) with | nil=>simp | cons _ _ ih=>simp[qmc,qsc,mul_add,ih]
   exact had.trans_eq hm
  have hal:0≤((xV C.n s).map fun x=>
   ((vB C.rows C.n s x+(if aLo< s then vg C.rows C.n s x else 0):Int):ℚ)*V.v s x).sum:=by
   refine List.sum_nonneg fun z hz=>?_;rcases List.mem_map.mp hz with ⟨x,_,rfl⟩
   have hc:0≤ vB C.rows C.n s x+(if aLo< s then vg C.rows C.n s x else 0):=by
    by_cases hlt:aLo< s
    · rw[if_pos hlt];unfold vg;by_cases hby:vB C.rows C.n s x<0
      · rw[if_pos hby];omega
      · rw[if_neg hby];omega
    · rw[if_neg hlt,az0,hag hlt x]
   exact mul_nonneg (by exact_mod_cast hc) (w s x)
  have ham:((xV C.n s).map fun x=>
   if aLo< s then ((vg C.rows C.n s x:Int):ℚ) / (C.n:ℚ)*
    ((zL C.n s).map fun p=>
     if p.1== x then ((C.n - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0):Nat):ℚ)*V.Z s p.1 p.2 else 0).sum
   else 0).sum=
   ((zL C.n s).map fun p=>
    (if aLo< s && p.1≥1 then
     ((vg C.rows C.n s p.1:Int):ℚ) / (C.n:ℚ)*
     ((C.n - (s - 2) - p.1 - (if 2≤ p.1+p.2 then 1 else 0):Nat):ℚ)*V.Z s p.1 p.2
    else 0)).sum:=by
   by_cases hlt:aLo< s
   · simp only[hlt,itt,Bool.true_and]
     have hnd:(xV C.n s).Nodup:=by
      unfold xV;dsimp only;split_ifs
      · simp
      · exact List.nodup_range.map fun _ _ h=>by omega
     have hao:∀ p∈zL C.n s,p.1≥1→ p.1∈xV C.n s:=by
      intro p hp h1;have hv:=hy p hp;unfold w1 at hv;dsimp only at hv;unfold xV;dsimp only;by_cases h0:(s - 2== 0)=true
      · rw[if_pos h0] at hv ⊢;simp only[qba,beq_iff_eq] at hv;simp[hv.1]
      · rw[if_neg h0] at hv ⊢;simp only[qba,qbot,dq] at hv
        exact List.mem_map.mpr ⟨p.1 - 1,List.mem_range.mpr (by omega),by omega⟩
     have hap:∀ (xs:List Nat) (p:Nat×Nat) (val:ℚ),xs.Nodup→
      (xs.map fun x=>if p.1== x then val else 0).sum=if p.1∈xs then val else 0:=by
      intro xs p val hnd';induction xs with
      | nil=>simp
      | cons x tl ih=>
       rcases List.nodup_cons.mp hnd' with ⟨hx,htl⟩;simp only[qmc,qsc,List.mem_cons];by_cases he:p.1=x
       · subst he
         have haq:∀ (zs:List Nat),p.1∉zs→(zs.map fun y=>if p.1== y then val else 0).sum=0:=by
          intro zs;induction zs with | nil=>intro _;rfl | cons z ztl ihz=>
           intro hnz;simp only[List.mem_cons,not_or] at hnz
           simp only[qmc,qsc,show (p.1== z)=false by simp[hnz.1],bft,itf,za0,ihz hnz.2]
         simp only[beq_self_eq_true,itt,true_or,haq tl hx,az0]
       · simp only[show (p.1== x)=false by simp[he],bft,itf,za0,he,false_or,ih htl]
     have har:∀ (xs:List Nat) (ps:List (Nat×Nat)) (g:Nat→ Nat×Nat→ℚ),
      (xs.map fun x=>(ps.map fun p=>g x p).sum).sum=(ps.map fun p=>(xs.map fun x=>g x p).sum).sum:=by
      intro xs ps g;have hadd:∀ (qs:List (Nat×Nat)) (f1 f2:Nat×Nat→ℚ),
       (qs.map f1).sum+(qs.map f2).sum=(qs.map fun q=>f1 q+f2 q).sum:=fun qs f1 f2=>by
       induction qs with | nil=>simp | cons _ _ ihq=>simp only[qmc,qsc];linarith
      induction xs with
      | nil=>
       simp only[qmn,qsn];induction ps with | nil=>rfl | cons _ _ ihp=>change 0=0+(List.map (fun _ => (0:ℚ)) _).sum;rw[← ihp,az0]
      | cons x tl ih=>
       simp only[qmc,qsc,ih];exact hadd ps (g x) (fun p=>(tl.map fun x' =>g x' p).sum)
     have hat:((xV C.n s).map fun x=>
      ((vg C.rows C.n s x:Int):ℚ) / (C.n:ℚ)*
      ((zL C.n s).map fun p=>
       if p.1== x then ((C.n - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0):Nat):ℚ)*V.Z s p.1 p.2 else 0).sum).sum=
      ((xV C.n s).map fun x=>((zL C.n s).map fun p=>
       if p.1== x then ((vg C.rows C.n s p.1:Int):ℚ) / (C.n:ℚ)*
        ((C.n - (s - 2) - p.1 - (if 2≤ p.1+p.2 then 1 else 0):Nat):ℚ)*V.Z s p.1 p.2 else 0).sum).sum:=by
      refine congrArg List.sum (mcl fun x _ => ?_);have hm:∀ (ps:List (Nat×Nat)) (c:ℚ),c*(ps.map fun p=>if p.1== x then ((C.n - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0):Nat):ℚ)*V.Z s p.1 p.2 else 0).sum=
       (ps.map fun p=>if p.1== x then c*(((C.n - (s - 2) - p.1 - (if 2≤ p.1+p.2 then 1 else 0):Nat):ℚ)*V.Z s p.1 p.2) else 0).sum:=by
       intro ps c;induction ps with | nil=>simp | cons p ptl ihp=>
        simp only[qmc,qsc,mul_add,ihp];by_cases hpx:p.1=x
        · subst hpx;simp only[beq_self_eq_true,itt]
        · simp only[show (p.1== x)=false by simp[hpx],bft,itf,mul_zero]
      have h:=hm (zL C.n s) (((vg C.rows C.n s x:Int):ℚ) / (C.n:ℚ));rw[h];refine congrArg List.sum (mcl fun p _ => ?_);by_cases hpx:p.1=x
      · subst hpx;simp only[beq_self_eq_true,itt,mul_assoc]
      · simp only[show (p.1== x)=false by simp[hpx],bft,itf]
     rw[hat,har];refine congrArg List.sum (mcl fun p hp=>?_);rw[hap _ p _ hnd];by_cases h1:p.1≥1
     · simp[h1,hao p hp h1]
     · have hau:p.1∉xV C.n s:=by
        intro hm;unfold xV at hm;dsimp only at hm;split_ifs at hm
        · simp at hm;omega
        · rcases List.mem_map.mp hm with ⟨k,_,hk⟩;omega
       simp[h1,hau]
   · simp[hlt]
  have hav:((zL C.n s).map fun p=>((wk C.rows C.n aLo s p.1 p.2:Int):ℚ) / (2*(C.n:ℚ))*V.Z s p.1 p.2).sum+
   ((zL C.n s).map fun p=>
    (if aLo< s && p.1≥1 then
     ((vg C.rows C.n s p.1:Int):ℚ) / (C.n:ℚ)*
     ((C.n - (s - 2) - p.1 - (if 2≤ p.1+p.2 then 1 else 0):Nat):ℚ)*V.Z s p.1 p.2
    else 0)).sum=
   ((zL C.n s).map fun p=>
    let (a0,a1,a2,bx,by_,cz,p40,p31,p30):=vS C.rows s
    ((a0*((p.1*(p.1 - 1) / 2:Nat):Int)+a1*((p.1:Int)*(p.2:Int))+
     a2*((p.2*(p.2 - 1) / 2:Nat):Int)+bx*(p.1:Int)+by_*(p.2:Int)+cz+
     (if (s== 5 || s== 6) && p.1≥4 then p40 else 0)+
     (if s== 5 && p.1≥3 && p.2≥1 then p31 else 0)+
     (if s== 4 && p.1≥3 then p30 else 0):Int):ℚ)*V.Z s p.1 p.2).sum:=by
   have haw:∀ (ps:List (Nat×Nat)) (f g:Nat×Nat→ℚ),
    (ps.map f).sum+(ps.map g).sum=(ps.map fun p=>f p+g p).sum:=fun ps f g=>by
    induction ps with | nil=>simp | cons _ _ ih=>simp only[qmc,qsc];linarith
   rw[haw];refine congrArg List.sum (mcl fun p hp=>?_);have hvz:=hy p hp;unfold w1 at hvz;dsimp only at hvz;unfold wk;rcases vS C.rows s with ⟨a0,a1,a2,bx,by_,cz,p40,p31,p30⟩
   have hay:(C.n:ℚ)≠0:=by positivity
   by_cases hcn:aLo< s∧p.1≥1
   · have haz:s - 2+p.1+(if 2≤ p.1+p.2 then 1 else 0)≤ C.n:=by
      by_cases h0:(s - 2== 0)=true
      · rw[if_pos h0] at hvz;simp only[beq_iff_eq] at h0;simp only[qba,beq_iff_eq] at hvz
        by_cases h2:2≤ p.1+p.2 <;> simp only[h2,itt,itf] <;> omega
      · rw[if_neg h0] at hvz;simp only[qba,qbot,dq] at hvz;dsimp[bHi,vr] at hs2
        have hs3:3≤ s:=by
         have:s - 2≠0:=fun hz=>h0 (by simp[hz])
         omega
        by_cases h2:2≤ p.1+p.2 <;> simp only[h2,itt,itf] <;> omega
     have hba:((C.n - (s - 2) - p.1 - (if 2≤ p.1+p.2 then 1 else 0):Nat):ℚ)=
      (C.n:ℚ) - ((s - 2:Nat):ℚ) - (p.1:ℚ) - (if 2≤ p.1+p.2 then (1:ℚ) else 0):=by
      by_cases h2:2≤ p.1+p.2
      · simp only[h2,itt] at haz ⊢
        rw[Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega)];simp only[Nat.cast_one]
      · simp only[h2,itf,Nat.sub_zero,sub_zero] at haz ⊢
        rw[Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
     simp only[hcn.1,hcn.2,decide_true,bat,itt,hba];field_simp[hay];simp only[Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_sub,Int.cast_natCast,Int.cast_zero,Int.cast_ofNat,Int.cast_one,Int.cast_ite];by_cases hc1:((s== 5 || s== 6) && decide (p.1≥4))=true <;>
     by_cases hc2:(s== 5 && decide (p.1≥3) && decide (p.2≥1))=true <;>
     by_cases hc3:(s== 4 && decide (p.1≥3))=true <;>
     simp only[hc1,hc2,hc3,bft,itt,itf] <;> (try by_cases h2:2≤ p.1+p.2 <;> simp only[h2,itt,itf]) <;> ring
   · have hbb:(decide (aLo< s) && decide (p.1≥1))=false:=by
      rw[Bool.and_eq_false_iff];by_contra hh;push_neg at hh;exact hcn ⟨of_decide_eq_true (Bool.eq_true_of_not_eq_false hh.1),of_decide_eq_true (Bool.eq_true_of_not_eq_false hh.2)⟩
     simp only[hbb,bft,itf,az0];field_simp[hay];simp only[Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_sub,Int.cast_natCast,Int.cast_zero,Int.cast_ofNat,Int.cast_one,Int.cast_ite];by_cases hc1:((s== 5 || s== 6) && decide (p.1≥4))=true <;>
     by_cases hc2:(s== 5 && decide (p.1≥3) && decide (p.2≥1))=true <;>
     by_cases hc3:(s== 4 && decide (p.1≥3))=true <;>
     simp only[hc1,hc2,hc3,bft,itt,itf] <;> (try by_cases h2:2≤ p.1+p.2 <;> simp only[h2,itt,itf]) <;> ring
  have hbc:((xV C.n s).map fun x=>
   ((vB C.rows C.n s x+(if aLo< s then vg C.rows C.n s x else 0):Int):ℚ)*V.v s x).sum -
   ((xV C.n s).map fun x=>
    if aLo< s then ((vg C.rows C.n s x:Int):ℚ)*V.v s x else 0).sum=
   ((xV C.n s).map fun x=>(vB C.rows C.n s x:ℚ)*V.v s x).sum:=by
   have hbd:∀ (xs:List Nat) (f g:Nat→ℚ),(xs.map f).sum - (xs.map g).sum=(xs.map fun x=>f x - g x).sum:=fun xs f g=>by
    induction xs with | nil=>simp | cons _ _ ih=>simp only[qmc,qsc];linarith
   rw[hbd];refine congrArg List.sum (mcl fun x _ => ?_);split_ifs <;> push_cast <;> ring
  have hbe:((xV C.n s).map fun x=>
   if aLo< s then ((vg C.rows C.n s x:Int):ℚ) / (C.n:ℚ)*
    (((zL C.n s).map fun p=>
     if p.1== x then ((C.n - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0):Nat):ℚ)*V.Z s p.1 p.2 else 0).sum -
     (C.n:ℚ)*V.v s x)
   else 0).sum=
   ((xV C.n s).map fun x=>
    if aLo< s then ((vg C.rows C.n s x:Int):ℚ) / (C.n:ℚ)*
     ((zL C.n s).map fun p=>
      if p.1== x then ((C.n - (s - 2) - x - (if 2≤ x+p.2 then 1 else 0):Nat):ℚ)*V.Z s p.1 p.2 else 0).sum
    else 0).sum -
   ((xV C.n s).map fun x=>
    if aLo< s then ((vg C.rows C.n s x:Int):ℚ)*V.v s x else 0).sum:=by
   have hay:(C.n:ℚ)≠0:=by positivity
   have hbd:∀ (xs:List Nat) (f g:Nat→ℚ),(xs.map f).sum - (xs.map g).sum=(xs.map fun x=>f x - g x).sum:=fun xs f g=>by
    induction xs with | nil=>simp | cons _ _ ih=>simp only[qmc,qsc];linarith
   rw[hbd];refine congrArg List.sum (mcl fun x _ => ?_);split_ifs <;> (try field_simp[hay]) <;> ring
  linarith [hak,haj,hae,hal,ham,hav,hbc,hbe]
 have hlhs:((List.range (bHi+1 - aLo)).map fun ds=>
  let s:=aLo+ds;let mz:=vt C.rows C.n aLo s
  if mz== 0 then (0:ℚ) else (va D mz 1 (2*C.n):ℚ)*V.U s).sum=
  (D:ℚ)*((List.range (bHi+1 - aLo)).map fun ds=>
   ((vt C.rows C.n aLo (aLo+ds):Int):ℚ) / (2*(C.n:ℚ))*V.U (aLo+ds)).sum:=by
  induction (List.range (bHi+1 - aLo)) with
  | nil=>simp
  | cons ds tl ih=>
   simp only[qmc,qsc,ih];by_cases h0:vt C.rows C.n aLo (aLo+ds)=0
   · simp[h0]
   · simp only[show (vt C.rows C.n aLo (aLo+ds)== 0)=false by simp[h0],bft,itf,vm j hok2n];push_cast;ring
 rw[hlhs];refine mul_le_mul_of_nonneg_left ?_ l;have hbg:((List.range (bHi+1 - aLo)).map fun ds=>
  ((vt C.rows C.n aLo (aLo+ds):Int):ℚ) / (2*(C.n:ℚ))*V.U (aLo+ds)).sum≤
  ((List.range (bHi+1 - aLo)).map fun ds=>
   let s:=aLo+ds
   ((zL C.n s).map fun p=>
    let (a0,a1,a2,bx,by_,cz,p40,p31,p30):=vS C.rows s
    ((a0*((p.1*(p.1 - 1) / 2:Nat):Int)+a1*((p.1:Int)*(p.2:Int))+
     a2*((p.2*(p.2 - 1) / 2:Nat):Int)+bx*(p.1:Int)+by_*(p.2:Int)+cz+
     (if (s== 5 || s== 6) && p.1≥4 then p40 else 0)+
     (if s== 5 && p.1≥3 && p.2≥1 then p31 else 0)+
     (if s== 4 && p.1≥3 then p30 else 0):Int):ℚ)*V.Z s p.1 p.2).sum+
   ((xV C.n s).map fun x=>(vB C.rows C.n s x:ℚ)*V.v s x).sum).sum:=by
  have aux:∀ (dsList:List Nat),(∀ ds∈dsList,aLo+ds≤ bHi)→
   (dsList.map fun ds=>((vt C.rows C.n aLo (aLo+ds):Int):ℚ) / (2*(C.n:ℚ))*V.U (aLo+ds)).sum≤
   (dsList.map fun ds=>
    let s:=aLo+ds
    ((zL C.n s).map fun p=>
     let (a0,a1,a2,bx,by_,cz,p40,p31,p30):=vS C.rows s
     ((a0*((p.1*(p.1 - 1) / 2:Nat):Int)+a1*((p.1:Int)*(p.2:Int))+
      a2*((p.2*(p.2 - 1) / 2:Nat):Int)+bx*(p.1:Int)+by_*(p.2:Int)+cz+
      (if (s== 5 || s== 6) && p.1≥4 then p40 else 0)+
      (if s== 5 && p.1≥3 && p.2≥1 then p31 else 0)+
      (if s== 4 && p.1≥3 then p30 else 0):Int):ℚ)*V.Z s p.1 p.2).sum+
    ((xV C.n s).map fun x=>(vB C.rows C.n s x:ℚ)*V.v s x).sum).sum:=by
   intro dsList;induction dsList with | nil=>intro _;simp | cons ds tl ih=>
    intro hd;simp only[qmc,qsc]
    exact add_le_add (ht (aLo+ds) (by omega) (hd ds (by simp))) (ih fun d' hd' =>hd d' (by simp[hd']))
  exact aux _ (fun ds hds=>by have:=List.mem_range.mp hds;omega)
 have hbh:((List.range (bHi+1 - aLo)).map fun ds=>
  let s:=aLo+ds
  ((zL C.n s).map fun p=>
   let (a0,a1,a2,bx,by_,cz,p40,p31,p30):=vS C.rows s
   ((a0*((p.1*(p.1 - 1) / 2:Nat):Int)+a1*((p.1:Int)*(p.2:Int))+
    a2*((p.2*(p.2 - 1) / 2:Nat):Int)+bx*(p.1:Int)+by_*(p.2:Int)+cz+
    (if (s== 5 || s== 6) && p.1≥4 then p40 else 0)+
    (if s== 5 && p.1≥3 && p.2≥1 then p31 else 0)+
    (if s== 4 && p.1≥3 then p30 else 0):Int):ℚ)*V.Z s p.1 p.2).sum+
  ((xV C.n s).map fun x=>(vB C.rows C.n s x:ℚ)*V.v s x).sum).sum=
  (C.rows.map fun r=>(r.2.2.2:ℚ)*v8 V r.1 r.2.1).sum:=by
  let zStep (s:Nat) (init:Int×Int×Int×Int×Int×Int×Int×Int×Int) (r:Nat×Int×Int×Int):=
   let (tid,a1r,_,y):=r;let sn:=a1r.toNat
   if tid== 38 && sn== s then (init.1+y,init.2.1,init.2.2.1,init.2.2.2.1,init.2.2.2.2.1,init.2.2.2.2.2.1,init.2.2.2.2.2.2.1,init.2.2.2.2.2.2.2.1,init.2.2.2.2.2.2.2.2)
   else if tid== 39 && sn== s then (init.1,init.2.1+y,init.2.2.1,init.2.2.2.1,init.2.2.2.2.1,init.2.2.2.2.2.1,init.2.2.2.2.2.2.1,init.2.2.2.2.2.2.2.1,init.2.2.2.2.2.2.2.2)
   else if tid== 40 && sn== s then (init.1,init.2.1,init.2.2.1+y,init.2.2.2.1,init.2.2.2.2.1,init.2.2.2.2.2.1,init.2.2.2.2.2.2.1,init.2.2.2.2.2.2.2.1,init.2.2.2.2.2.2.2.2)
   else if tid== 41 && sn== s then (init.1,init.2.1,init.2.2.1,init.2.2.2.1+y,init.2.2.2.2.1,init.2.2.2.2.2.1,init.2.2.2.2.2.2.1,init.2.2.2.2.2.2.2.1,init.2.2.2.2.2.2.2.2)
   else if tid== 42 && sn== s then (init.1,init.2.1,init.2.2.1,init.2.2.2.1,init.2.2.2.2.1+y,init.2.2.2.2.2.1,init.2.2.2.2.2.2.1,init.2.2.2.2.2.2.2.1,init.2.2.2.2.2.2.2.2)
   else if tid== 37 && sn== s then (init.1,init.2.1,init.2.2.1,init.2.2.2.1,init.2.2.2.2.1,init.2.2.2.2.2.1+y,init.2.2.2.2.2.2.1,init.2.2.2.2.2.2.2.1,init.2.2.2.2.2.2.2.2)
   else if (tid== 1 && s== 5) || (tid== 2 && s== 6) || (tid== 3 && s== 6) then (init.1,init.2.1,init.2.2.1,init.2.2.2.1,init.2.2.2.2.1,init.2.2.2.2.2.1,init.2.2.2.2.2.2.1 - y,init.2.2.2.2.2.2.2.1,init.2.2.2.2.2.2.2.2)
   else if tid== 0 && s== 5 then (init.1,init.2.1,init.2.2.1,init.2.2.2.1,init.2.2.2.2.1,init.2.2.2.2.2.1,init.2.2.2.2.2.2.1,init.2.2.2.2.2.2.2.1 - y,init.2.2.2.2.2.2.2.2)
   else if tid== 4 && s== 4 then (init.1,init.2.1,init.2.2.1,init.2.2.2.1,init.2.2.2.2.1,init.2.2.2.2.2.1,init.2.2.2.2.2.2.1,init.2.2.2.2.2.2.2.1,init.2.2.2.2.2.2.2.2 - y)
   else init
  let zEval (s:Nat) (t:Int×Int×Int×Int×Int×Int×Int×Int×Int):ℚ:=
   ((zL C.n s).map fun p=>
    ((t.1*((p.1*(p.1 - 1) / 2:Nat):Int)+t.2.1*((p.1:Int)*(p.2:Int))+
     t.2.2.1*((p.2*(p.2 - 1) / 2:Nat):Int)+t.2.2.2.1*(p.1:Int)+t.2.2.2.2.1*(p.2:Int)+t.2.2.2.2.2.1+
     (if (s== 5 || s== 6) && p.1≥4 then t.2.2.2.2.2.2.1 else 0)+
     (if s== 5 && p.1≥3 && p.2≥1 then t.2.2.2.2.2.2.2.1 else 0)+
     (if s== 4 && p.1≥3 then t.2.2.2.2.2.2.2.2 else 0):Int):ℚ)*V.Z s p.1 p.2).sum
  let vStep (s x:Nat) (acc:Int) (r:Nat×Int×Int×Int):Int:=
   if r.1== 43 && r.2.1.toNat== s then acc+r.2.2.2
   else if r.1== 44 && r.2.1.toNat== s then acc - (C.n*x:Nat)*r.2.2.2
   else acc
  let vEval (s:Nat) (f:Nat→ Int):ℚ:=((xV C.n s).map fun x=>(f x:ℚ)*V.v s x).sum
  have hbi:∀ (s:Nat) (t1 t2:Int×Int×Int×Int×Int×Int×Int×Int×Int),
   zEval s (t1.1+t2.1,t1.2.1+t2.2.1,t1.2.2.1+t2.2.2.1,t1.2.2.2.1+t2.2.2.2.1,
    t1.2.2.2.2.1+t2.2.2.2.2.1,t1.2.2.2.2.2.1+t2.2.2.2.2.2.1,t1.2.2.2.2.2.2.1+t2.2.2.2.2.2.2.1,
    t1.2.2.2.2.2.2.2.1+t2.2.2.2.2.2.2.2.1,t1.2.2.2.2.2.2.2.2+t2.2.2.2.2.2.2.2.2)=zEval s t1+zEval s t2:=by
   intro s t1 t2;dsimp only[zEval]
   have hbj:∀ (ps:List (Nat×Nat)) (f g:Nat×Nat→ℚ),(ps.map fun p=>f p+g p).sum=(ps.map f).sum+(ps.map g).sum:=by
    intro ps f g;induction ps with | nil=>simp | cons _ _ ih=>simp only[qmc,qsc];linarith
   rw[← hbj];refine congrArg List.sum (mcl fun p _ => ?_);split_ifs <;> push_cast <;> ring
  have hbk:∀ (s:Nat) (init:Int×Int×Int×Int×Int×Int×Int×Int×Int) (r:Nat×Int×Int×Int),
   zStep s init r=
    (init.1+(zStep s (0,0,0,0,0,0,0,0,0) r).1,init.2.1+(zStep s (0,0,0,0,0,0,0,0,0) r).2.1,
     init.2.2.1+(zStep s (0,0,0,0,0,0,0,0,0) r).2.2.1,init.2.2.2.1+(zStep s (0,0,0,0,0,0,0,0,0) r).2.2.2.1,
     init.2.2.2.2.1+(zStep s (0,0,0,0,0,0,0,0,0) r).2.2.2.2.1,init.2.2.2.2.2.1+(zStep s (0,0,0,0,0,0,0,0,0) r).2.2.2.2.2.1,
     init.2.2.2.2.2.2.1+(zStep s (0,0,0,0,0,0,0,0,0) r).2.2.2.2.2.2.1,
     init.2.2.2.2.2.2.2.1+(zStep s (0,0,0,0,0,0,0,0,0) r).2.2.2.2.2.2.2.1,
     init.2.2.2.2.2.2.2.2+(zStep s (0,0,0,0,0,0,0,0,0) r).2.2.2.2.2.2.2.2):=by
   intro s init r;rcases init with ⟨a,b,c,d,e,f,g,h,i⟩;rcases r with ⟨tid,a1r,a2r,y⟩;dsimp only[zStep];by_cases h1:(tid== 38 && a1r.toNat== s)=true;· simp[h1]
   simp only[h1,bft,itf];by_cases h2:(tid== 39 && a1r.toNat== s)=true;· simp[h2]
   simp only[h2,bft,itf];by_cases h3:(tid== 40 && a1r.toNat== s)=true;· simp[h3]
   simp only[h3,bft,itf];by_cases h4:(tid== 41 && a1r.toNat== s)=true;· simp[h4]
   simp only[h4,bft,itf];by_cases h5:(tid== 42 && a1r.toNat== s)=true;· simp[h5]
   simp only[h5,bft,itf];by_cases h6:(tid== 37 && a1r.toNat== s)=true;· simp[h6]
   simp only[h6,bft,itf];by_cases h7:((tid== 1 && s== 5) || (tid== 2 && s== 6) || (tid== 3 && s== 6))=true;· simp[h7,Int.sub_eq_add_neg]
   simp only[h7,bft,itf];by_cases h8:(tid== 0 && s== 5)=true;· simp[h8,Int.sub_eq_add_neg]
   simp only[h8,bft,itf];by_cases h9:(tid== 4 && s== 4)=true <;> simp[h9,Int.sub_eq_add_neg]
  have hbl:∀ (rs:List (Nat×Int×Int×Int)) (s:Nat) (init:Int×Int×Int×Int×Int×Int×Int×Int×Int),
   zEval s (rs.foldl (zStep s) init)=zEval s init+(rs.map fun r=>zEval s (zStep s (0,0,0,0,0,0,0,0,0) r)).sum:=by
   intro rs s;induction rs with | nil=>intro _;simp | cons r tl ih=>
    intro init;simp only[lfc,qmc,qsc,ih];rw[hbk s init r,hbi];ring
  have hbm:∀ (rs:List (Nat×Int×Int×Int)) (s x:Nat) (init:Int),
   rs.foldl (vStep s x) init=init+(rs.map fun r=>vStep s x 0 r).sum:=by
   intro rs s x;induction rs with | nil=>intro _;simp | cons r tl ih=>
    intro init;simp only[lfc,qmc,qsc,ih];dsimp only[vStep];by_cases h43:(r.1== 43 && r.2.1.toNat== s)=true;· simp[h43];omega
    by_cases h44:(r.1== 44 && r.2.1.toNat== s)=true <;> simp[h43,h44] <;> omega
  have hbn:∀ (rs:List (Nat×Int×Int×Int)),
   (∀ r∈rs,vw C.n C.hFix C.uWin r=true)→
   ((List.range (bHi+1 - aLo)).map fun ds=>
    zEval (aLo+ds) (vS rs (aLo+ds))+vEval (aLo+ds) (fun x=>vB rs C.n (aLo+ds) x)).sum=
   (rs.map fun r=>(r.2.2.2:ℚ)*v8 V r.1 r.2.1).sum:=by
   have hbo:∀ (s0:Nat) (g:ℚ),aLo≤ s0→ s0≤ bHi→
    ((List.range (bHi+1 - aLo)).map fun ds=>if aLo+ds=s0 then g else 0).sum=g:=by
    intro s0 g h1 h2
    have aux:∀ k:Nat,((List.range k).map fun ds=>if aLo+ds=s0 then g else 0).sum=if s0< aLo+k then g else 0:=fun k=>by
     induction k with | zero=>simp;omega | succ k ih=>
      rw[List.range_succ,List.map_append,List.sum_append,ih,List.map_singleton,List.sum_singleton];by_cases hk:aLo+k=s0
      · rw[if_neg (by omega),if_pos hk,if_pos (by omega)];ring
      · rw[if_neg hk,az0];by_cases hl:s0< aLo+k <;> simp[hl,show s0< aLo+(k+1)↔s0< aLo+k by omega]
    rw[aux,if_pos (by omega)]
   have hbp:∀ (s:Nat) (f:Nat→ Nat→ℚ),
    (zL C.n s).foldl (fun acc p=>acc+f p.1 p.2*V.Z s p.1 p.2) 0=
    ((zL C.n s).map fun p=>f p.1 p.2*V.Z s p.1 p.2).sum:=fun s f=>by
    have aux:∀ (L:List (Nat×Nat)) (init:ℚ),
     L.foldl (fun acc p=>acc+f p.1 p.2*V.Z s p.1 p.2) init=init+(L.map fun p=>f p.1 p.2*V.Z s p.1 p.2).sum:=by
     intro L;induction L with | nil=>intro _;simp | cons p tl ih=>intro init;simp only[lfc,qmc,qsc,ih];ring
    simpa using aux _ 0
   have hbq:∀ (s:Nat) (f:Nat→ℚ),
    (xV C.n s).foldl (fun acc x=>acc+f x*V.v s x) 0=
    ((xV C.n s).map fun x=>f x*V.v s x).sum:=fun s f=>by
    have aux:∀ (L:List Nat) (init:ℚ),
     L.foldl (fun acc x=>acc+f x*V.v s x) init=init+(L.map fun x=>f x*V.v s x).sum:=by
     intro L;induction L with | nil=>intro _;simp | cons x tl ih=>intro init;simp only[lfc,qmc,qsc,ih];ring
    simpa using aux _ 0
   have hbr:∀ {α:Type} (L:List α) (c:ℚ) (f:α→ℚ),
    c*(L.map f).sum=(L.map fun x=>c*f x).sum:=fun L c f=>by
    induction L with | nil=>simp | cons _ _ ih=>simp only[qmc,qsc,mul_add,ih]
   have h1:∀ r,vw C.n C.hFix C.uWin r=true→
    ((List.range (bHi+1 - aLo)).map fun ds=>
     zEval (aLo+ds) (zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) r)+vEval (aLo+ds) (fun x=>vStep (aLo+ds) x 0 r)).sum=
    (r.2.2.2:ℚ)*v8 V r.1 r.2.1:=by
    rintro ⟨tid,a1r,a2r,y⟩ hf
    unfold vw at hf;dsimp only at hf;simp only[qba] at hf;have hd:=hf.1.2
    have hve:∀ s,vEval s (fun _ => 0)=0:=fun s=>by simp[vEval]
    have hbt:∀ s,zEval s (0,0,0,0,0,0,0,0,0)=0:=fun s=>by simp[zEval]
    match tid with
    | 0=>
     have h10:C.n=10:=by simpa using hd
     have hb:aLo≤5∧5≤ bHi:=by dsimp[aLo,bHi,vk,vr];rw[h10];omega
     have heq:∀ ds,zEval (aLo+ds) (zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (0,a1r,a2r,y))+vEval (aLo+ds) (fun x=>vStep (aLo+ds) x 0 (0,a1r,a2r,y))=
      if aLo+ds=5 then (y:ℚ)*v8 V 0 a1r else 0:=fun ds=>by
      have hv0:(fun x=>vStep (aLo+ds) x 0 (0,a1r,a2r,y))=fun _ => 0:=funext fun x=>rfl;rw[hv0,hve,az0];by_cases h5:aLo+ds=5
      · have hz5:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (0,a1r,a2r,y)=(0,0,0,0,0,0,0,-y,0):=by dsimp only[zStep];simp[h5]
        rw[if_pos h5,hz5,h5];rw[show v8 V 0 a1r=-(zL V.n 5).foldl (fun acc p=>acc+(if 3≤ p.1 && 1≤ p.2 then 1 else 0)*V.Z 5 p.1 p.2) 0 from rfl];dsimp only[zEval];rw[hn,mul_neg,hbp 5 (fun x y=>if 3≤ x && 1≤ y then 1 else 0)]
        have hby:∀ (ps:List (Nat×Nat)) (u:Nat×Nat→ℚ),(y:ℚ)*-(ps.map u).sum=(ps.map fun p=>-(y:ℚ)*u p).sum:=fun ps u=>by
         induction ps with | nil=>simp | cons _ _ ih=>simp only[qmc,qsc];linarith
        rw[hbr]
        have hbz:∀ (ps:List (Nat×Nat)) (u:Nat×Nat→ℚ),-(ps.map u).sum=(ps.map fun p=>-u p).sum:=fun ps u=>by
         induction ps with | nil=>simp | cons _ _ ih=>simp only[qmc,qsc];linarith
        rw[hbz];refine congrArg List.sum (mcl fun p _ => ?_);simp only[Bool.true_and,qbot,dq,beq_self_eq_true,Nat.reduceBEq,Bool.false_or,Bool.false_and,itf];by_cases h31:3≤ p.1∧1≤ p.2
        · simp[h31]
        · have hb':(decide (3≤ p.1) && decide (1≤ p.2))=false:=by rcases not_and_or.mp h31 with h | h <;> simp[h]
          simp[hb',h31]
      · have hz0:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (0,a1r,a2r,y)=(0,0,0,0,0,0,0,0,0):=by
         dsimp only[zStep];simp[h5]
        rw[if_neg h5,hz0,hbt]
     simp_rw[heq];exact hbo 5 _ hb.1 hb.2
    | 1=>
     have h10:C.n=10:=by simpa using hd
     have hb:aLo≤5∧5≤ bHi:=by dsimp[aLo,bHi,vk,vr];rw[h10];omega
     have heq:∀ ds,zEval (aLo+ds) (zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (1,a1r,a2r,y))+vEval (aLo+ds) (fun x=>vStep (aLo+ds) x 0 (1,a1r,a2r,y))=
      if aLo+ds=5 then (y:ℚ)*v8 V 1 a1r else 0:=fun ds=>by
      have hv0:(fun x=>vStep (aLo+ds) x 0 (1,a1r,a2r,y))=fun _ => 0:=funext fun x=>rfl;rw[hv0,hve,az0];by_cases h5:aLo+ds=5
      · have hz5:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (1,a1r,a2r,y)=(0,0,0,0,0,0,-y,0,0):=by dsimp only[zStep];simp[h5]
        rw[if_pos h5,hz5,h5];rw[show v8 V 1 a1r=-(zL V.n 5).foldl (fun acc p=>acc+(if 4≤ p.1 then 1 else 0)*V.Z 5 p.1 p.2) 0 from rfl];dsimp only[zEval];rw[hn,mul_neg,hbp 5 (fun x _ => if 4≤ x then 1 else 0),hbr]
        have hbz:∀ (ps:List (Nat×Nat)) (u:Nat×Nat→ℚ),-(ps.map u).sum=(ps.map fun p=>-u p).sum:=fun ps u=>by
         induction ps with | nil=>simp | cons _ _ ih=>simp only[qmc,qsc];linarith
        rw[hbz];refine congrArg List.sum (mcl fun p _ => ?_);simp only[Nat.reduceBEq,Bool.true_or,Bool.true_and,Bool.false_and,itf,dq];split_ifs <;> push_cast <;> ring
      · have hz0:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (1,a1r,a2r,y)=(0,0,0,0,0,0,0,0,0):=by dsimp only[zStep];simp[h5]
        rw[if_neg h5,hz0,hbt]
     simp_rw[heq];exact hbo 5 _ hb.1 hb.2
    | 2=>
     have h10:C.n=10:=by simpa using hd
     have hb:aLo≤6∧6≤ bHi:=by dsimp[aLo,bHi,vk,vr];rw[h10];omega
     have heq:∀ ds,zEval (aLo+ds) (zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (2,a1r,a2r,y))+vEval (aLo+ds) (fun x=>vStep (aLo+ds) x 0 (2,a1r,a2r,y))=
      if aLo+ds=6 then (y:ℚ)*v8 V 2 a1r else 0:=fun ds=>by
      have hv0:(fun x=>vStep (aLo+ds) x 0 (2,a1r,a2r,y))=fun _ => 0:=funext fun x=>rfl;rw[hv0,hve,az0];by_cases h6:aLo+ds=6
      · have hz6:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (2,a1r,a2r,y)=(0,0,0,0,0,0,-y,0,0):=by dsimp only[zStep];simp[h6]
        rw[if_pos h6,hz6,h6];rw[show v8 V 2 a1r=-(zL V.n 6).foldl (fun acc p=>acc+(if 4≤ p.1 then 1 else 0)*V.Z 6 p.1 p.2) 0 from rfl];dsimp only[zEval];rw[hn,mul_neg,hbp 6 (fun x _ => if 4≤ x then 1 else 0),hbr]
        have hbz:∀ (ps:List (Nat×Nat)) (u:Nat×Nat→ℚ),-(ps.map u).sum=(ps.map fun p=>-u p).sum:=fun ps u=>by
         induction ps with | nil=>simp | cons _ _ ih=>simp only[qmc,qsc];linarith
        rw[hbz];refine congrArg List.sum (mcl fun p _ => ?_);simp only[Nat.reduceBEq,Bool.or_true,Bool.true_and,Bool.false_and,itf,dq];split_ifs <;> push_cast <;> ring
      · have hz0:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (2,a1r,a2r,y)=(0,0,0,0,0,0,0,0,0):=by dsimp only[zStep];simp[h6]
        rw[if_neg h6,hz0,hbt]
     simp_rw[heq];exact hbo 6 _ hb.1 hb.2
    | 3=>
     have h12:C.n=12:=by simpa using hd
     have hb:aLo≤6∧6≤ bHi:=by dsimp[aLo,bHi,vk,vr];rw[h12];omega
     have heq:∀ ds,zEval (aLo+ds) (zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (3,a1r,a2r,y))+vEval (aLo+ds) (fun x=>vStep (aLo+ds) x 0 (3,a1r,a2r,y))=
      if aLo+ds=6 then (y:ℚ)*v8 V 3 a1r else 0:=fun ds=>by
      have hv0:(fun x=>vStep (aLo+ds) x 0 (3,a1r,a2r,y))=fun _ => 0:=funext fun x=>rfl;rw[hv0,hve,az0];by_cases h6:aLo+ds=6
      · have hz6:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (3,a1r,a2r,y)=(0,0,0,0,0,0,-y,0,0):=by dsimp only[zStep];simp[h6]
        rw[if_pos h6,hz6,h6];rw[show v8 V 3 a1r=-(zL V.n 6).foldl (fun acc p=>acc+(if 4≤ p.1 then 1 else 0)*V.Z 6 p.1 p.2) 0 from rfl];dsimp only[zEval];rw[hn,mul_neg,hbp 6 (fun x _ => if 4≤ x then 1 else 0),hbr]
        have hbz:∀ (ps:List (Nat×Nat)) (u:Nat×Nat→ℚ),-(ps.map u).sum=(ps.map fun p=>-u p).sum:=fun ps u=>by
         induction ps with | nil=>simp | cons _ _ ih=>simp only[qmc,qsc];linarith
        rw[hbz];refine congrArg List.sum (mcl fun p _ => ?_);simp only[Nat.reduceBEq,Bool.or_true,Bool.true_and,Bool.false_and,itf,dq];split_ifs <;> push_cast <;> ring
      · have hz0:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (3,a1r,a2r,y)=(0,0,0,0,0,0,0,0,0):=by dsimp only[zStep];simp[h6]
        rw[if_neg h6,hz0,hbt]
     simp_rw[heq];exact hbo 6 _ hb.1 hb.2
    | 4=>simp at hd
    | 37=>
     have hb:aLo≤ a1r.toNat∧a1r.toNat≤ bHi:=by simp only[qba,dq] at hd;exact hd
     have heq:∀ ds,zEval (aLo+ds) (zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (37,a1r,a2r,y))+vEval (aLo+ds) (fun x=>vStep (aLo+ds) x 0 (37,a1r,a2r,y))=
      if aLo+ds=a1r.toNat then (y:ℚ)*v8 V 37 a1r else 0:=fun ds=>by
      have hv0:(fun x=>vStep (aLo+ds) x 0 (37,a1r,a2r,y))=fun _ => 0:=funext fun x=>rfl;rw[hv0,hve,az0];by_cases hs:aLo+ds=a1r.toNat
      · have hz:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (37,a1r,a2r,y)=(0,0,0,0,0,y,0,0,0):=by dsimp only[zStep];simp[hs]
        rw[if_pos hs,hz,hs];rw[show v8 V 37 a1r=(zL V.n a1r.toNat).foldl (fun acc p=>acc+1*V.Z a1r.toNat p.1 p.2) 0 from rfl];dsimp only[zEval];rw[hn,hbp a1r.toNat (fun _ _ => 1),hbr]
        exact congrArg List.sum (mcl fun p _ => by split_ifs <;> simp only[Int.cast_add,Int.cast_mul,Int.cast_zero,Int.cast_natCast,Int.cast_ite,Nat.cast_mul] <;> ring)
      · have hz0:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (37,a1r,a2r,y)=(0,0,0,0,0,0,0,0,0):=by dsimp only[zStep];simp[Ne.symm hs]
        rw[if_neg hs,hz0,hbt]
     simp_rw[heq];exact hbo a1r.toNat _ hb.1 hb.2
    | 38=>
     have hb:aLo≤ a1r.toNat∧a1r.toNat≤ bHi:=by simp only[qba,dq] at hd;exact hd
     have heq:∀ ds,zEval (aLo+ds) (zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (38,a1r,a2r,y))+vEval (aLo+ds) (fun x=>vStep (aLo+ds) x 0 (38,a1r,a2r,y))=
      if aLo+ds=a1r.toNat then (y:ℚ)*v8 V 38 a1r else 0:=fun ds=>by
      have hv0:(fun x=>vStep (aLo+ds) x 0 (38,a1r,a2r,y))=fun _ => 0:=funext fun x=>rfl;rw[hv0,hve,az0];by_cases hs:aLo+ds=a1r.toNat
      · have hz:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (38,a1r,a2r,y)=(y,0,0,0,0,0,0,0,0):=by dsimp only[zStep];simp[hs]
        rw[if_pos hs,hz,hs];rw[show v8 V 38 a1r=(zL V.n a1r.toNat).foldl (fun acc p=>acc+((p.1*(p.1 - 1) / 2:Nat):ℚ)*V.Z a1r.toNat p.1 p.2) 0 from rfl];dsimp only[zEval];rw[hn,hbp a1r.toNat (fun x _ => ((x*(x - 1) / 2:Nat):ℚ)),hbr]
        exact congrArg List.sum (mcl fun p _ => by split_ifs <;> simp only[Int.cast_add,Int.cast_mul,Int.cast_zero,Int.cast_natCast,Int.cast_ite,Nat.cast_mul] <;> ring)
      · have hz0:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (38,a1r,a2r,y)=(0,0,0,0,0,0,0,0,0):=by dsimp only[zStep];simp[Ne.symm hs]
        rw[if_neg hs,hz0,hbt]
     simp_rw[heq];exact hbo a1r.toNat _ hb.1 hb.2
    | 39=>
     have hb:aLo≤ a1r.toNat∧a1r.toNat≤ bHi:=by simp only[qba,dq] at hd;exact hd
     have heq:∀ ds,zEval (aLo+ds) (zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (39,a1r,a2r,y))+vEval (aLo+ds) (fun x=>vStep (aLo+ds) x 0 (39,a1r,a2r,y))=
      if aLo+ds=a1r.toNat then (y:ℚ)*v8 V 39 a1r else 0:=fun ds=>by
      have hv0:(fun x=>vStep (aLo+ds) x 0 (39,a1r,a2r,y))=fun _ => 0:=funext fun x=>rfl;rw[hv0,hve,az0];by_cases hs:aLo+ds=a1r.toNat
      · have hz:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (39,a1r,a2r,y)=(0,y,0,0,0,0,0,0,0):=by dsimp only[zStep];simp[hs]
        rw[if_pos hs,hz,hs];rw[show v8 V 39 a1r=(zL V.n a1r.toNat).foldl (fun acc p=>acc+((p.1*p.2:Nat):ℚ)*V.Z a1r.toNat p.1 p.2) 0 from rfl];dsimp only[zEval];rw[hn,hbp a1r.toNat (fun x y=>((x*y:Nat):ℚ)),hbr]
        exact congrArg List.sum (mcl fun p _ => by split_ifs <;> simp only[Int.cast_add,Int.cast_mul,Int.cast_zero,Int.cast_natCast,Int.cast_ite,Nat.cast_mul] <;> ring)
      · have hz0:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (39,a1r,a2r,y)=(0,0,0,0,0,0,0,0,0):=by dsimp only[zStep];simp[Ne.symm hs]
        rw[if_neg hs,hz0,hbt]
     simp_rw[heq];exact hbo a1r.toNat _ hb.1 hb.2
    | 40=>
     have hb:aLo≤ a1r.toNat∧a1r.toNat≤ bHi:=by simp only[qba,dq] at hd;exact hd
     have heq:∀ ds,zEval (aLo+ds) (zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (40,a1r,a2r,y))+vEval (aLo+ds) (fun x=>vStep (aLo+ds) x 0 (40,a1r,a2r,y))=
      if aLo+ds=a1r.toNat then (y:ℚ)*v8 V 40 a1r else 0:=fun ds=>by
      have hv0:(fun x=>vStep (aLo+ds) x 0 (40,a1r,a2r,y))=fun _ => 0:=funext fun x=>rfl;rw[hv0,hve,az0];by_cases hs:aLo+ds=a1r.toNat
      · have hz:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (40,a1r,a2r,y)=(0,0,y,0,0,0,0,0,0):=by dsimp only[zStep];simp[hs]
        rw[if_pos hs,hz,hs];rw[show v8 V 40 a1r=(zL V.n a1r.toNat).foldl (fun acc p=>acc+((p.2*(p.2 - 1) / 2:Nat):ℚ)*V.Z a1r.toNat p.1 p.2) 0 from rfl];dsimp only[zEval];rw[hn,hbp a1r.toNat (fun _ y=>((y*(y - 1) / 2:Nat):ℚ)),hbr]
        exact congrArg List.sum (mcl fun p _ => by split_ifs <;> simp only[Int.cast_add,Int.cast_mul,Int.cast_zero,Int.cast_natCast,Int.cast_ite,Nat.cast_mul] <;> ring)
      · have hz0:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (40,a1r,a2r,y)=(0,0,0,0,0,0,0,0,0):=by dsimp only[zStep];simp[Ne.symm hs]
        rw[if_neg hs,hz0,hbt]
     simp_rw[heq];exact hbo a1r.toNat _ hb.1 hb.2
    | 41=>
     have hb:aLo≤ a1r.toNat∧a1r.toNat≤ bHi:=by simp only[qba,dq] at hd;exact hd
     have heq:∀ ds,zEval (aLo+ds) (zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (41,a1r,a2r,y))+vEval (aLo+ds) (fun x=>vStep (aLo+ds) x 0 (41,a1r,a2r,y))=
      if aLo+ds=a1r.toNat then (y:ℚ)*v8 V 41 a1r else 0:=fun ds=>by
      have hv0:(fun x=>vStep (aLo+ds) x 0 (41,a1r,a2r,y))=fun _ => 0:=funext fun x=>rfl;rw[hv0,hve,az0];by_cases hs:aLo+ds=a1r.toNat
      · have hz:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (41,a1r,a2r,y)=(0,0,0,y,0,0,0,0,0):=by dsimp only[zStep];simp[hs]
        rw[if_pos hs,hz,hs];rw[show v8 V 41 a1r=(zL V.n a1r.toNat).foldl (fun acc p=>acc+(p.1:ℚ)*V.Z a1r.toNat p.1 p.2) 0 from rfl];dsimp only[zEval];rw[hn,hbp a1r.toNat (fun x _ => (x:ℚ)),hbr]
        exact congrArg List.sum (mcl fun p _ => by split_ifs <;> simp only[Int.cast_add,Int.cast_mul,Int.cast_zero,Int.cast_natCast,Int.cast_ite,Nat.cast_mul] <;> ring)
      · have hz0:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (41,a1r,a2r,y)=(0,0,0,0,0,0,0,0,0):=by dsimp only[zStep];simp[Ne.symm hs]
        rw[if_neg hs,hz0,hbt]
     simp_rw[heq];exact hbo a1r.toNat _ hb.1 hb.2
    | 42=>
     have hb:aLo≤ a1r.toNat∧a1r.toNat≤ bHi:=by simp only[qba,dq] at hd;exact hd
     have heq:∀ ds,zEval (aLo+ds) (zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (42,a1r,a2r,y))+vEval (aLo+ds) (fun x=>vStep (aLo+ds) x 0 (42,a1r,a2r,y))=
      if aLo+ds=a1r.toNat then (y:ℚ)*v8 V 42 a1r else 0:=fun ds=>by
      have hv0:(fun x=>vStep (aLo+ds) x 0 (42,a1r,a2r,y))=fun _ => 0:=funext fun x=>rfl;rw[hv0,hve,az0];by_cases hs:aLo+ds=a1r.toNat
      · have hz:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (42,a1r,a2r,y)=(0,0,0,0,y,0,0,0,0):=by dsimp only[zStep];simp[hs]
        rw[if_pos hs,hz,hs];rw[show v8 V 42 a1r=(zL V.n a1r.toNat).foldl (fun acc p=>acc+(p.2:ℚ)*V.Z a1r.toNat p.1 p.2) 0 from rfl];dsimp only[zEval];rw[hn,hbp a1r.toNat (fun _ y=>(y:ℚ)),hbr]
        exact congrArg List.sum (mcl fun p _ => by split_ifs <;> simp only[Int.cast_add,Int.cast_mul,Int.cast_zero,Int.cast_natCast,Int.cast_ite,Nat.cast_mul] <;> ring)
      · have hz0:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (42,a1r,a2r,y)=(0,0,0,0,0,0,0,0,0):=by dsimp only[zStep];simp[Ne.symm hs]
        rw[if_neg hs,hz0,hbt]
     simp_rw[heq];exact hbo a1r.toNat _ hb.1 hb.2
    | 43=>
     have hb:aLo< a1r.toNat∧a1r.toNat≤ bHi:=by simp only[qba,dq] at hd;exact hd
     have heq:∀ ds,zEval (aLo+ds) (zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (43,a1r,a2r,y))+vEval (aLo+ds) (fun x=>vStep (aLo+ds) x 0 (43,a1r,a2r,y))=
      if aLo+ds=a1r.toNat then (y:ℚ)*v8 V 43 a1r else 0:=fun ds=>by
      have hz0:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (43,a1r,a2r,y)=(0,0,0,0,0,0,0,0,0):=rfl;rw[hz0,hbt,za0];by_cases hs:aLo+ds=a1r.toNat
      · have hv:(fun x=>vStep (aLo+ds) x 0 (43,a1r,a2r,y))=fun _ => y:=funext fun x=>by dsimp only[vStep];simp[hs]
        rw[if_pos hs,hv,hs];rw[show v8 V 43 a1r=(xV V.n a1r.toNat).foldl (fun acc x=>acc+1*V.v a1r.toNat x) 0 from rfl];dsimp only[vEval];rw[hn,hbq a1r.toNat (fun _ => 1),hbr];simp
      · have hv0:(fun x=>vStep (aLo+ds) x 0 (43,a1r,a2r,y))=fun _ => 0:=funext fun x=>by dsimp only[vStep];simp[Ne.symm hs]
        rw[if_neg hs,hv0,hve]
     simp_rw[heq];exact hbo a1r.toNat _ (le_of_lt hb.1) hb.2
    | 44=>
     have hb:aLo< a1r.toNat∧a1r.toNat≤ bHi:=by simp only[qba,dq] at hd;exact hd
     have heq:∀ ds,zEval (aLo+ds) (zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (44,a1r,a2r,y))+vEval (aLo+ds) (fun x=>vStep (aLo+ds) x 0 (44,a1r,a2r,y))=
      if aLo+ds=a1r.toNat then (y:ℚ)*v8 V 44 a1r else 0:=fun ds=>by
      have hz0:zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) (44,a1r,a2r,y)=(0,0,0,0,0,0,0,0,0):=rfl;rw[hz0,hbt,za0];by_cases hs:aLo+ds=a1r.toNat
      · have hv:(fun x=>vStep (aLo+ds) x 0 (44,a1r,a2r,y))=fun x=>-((C.n*x:Nat):Int)*y:=funext fun x=>by dsimp only[vStep];simp[hs]
        rw[if_pos hs,hv,hs];rw[show v8 V 44 a1r=-(xV V.n a1r.toNat).foldl (fun acc x=>acc+((V.n*x:Nat):ℚ)*V.v a1r.toNat x) 0 from rfl];dsimp only[vEval];rw[hn,mul_neg,hbq a1r.toNat (fun x=>((C.n*x:Nat):ℚ)),hbr]
        have hbz:∀ (xs:List Nat) (u:Nat→ℚ),-(xs.map u).sum=(xs.map fun x=>-u x).sum:=fun xs u=>by
         induction xs with | nil=>simp | cons _ _ ih=>simp only[qmc,qsc];linarith
        rw[hbz];exact congrArg List.sum (mcl fun x _ => by push_cast;ring)
      · have hv0:(fun x=>vStep (aLo+ds) x 0 (44,a1r,a2r,y))=fun _ => 0:=funext fun x=>by dsimp only[vStep];simp[Ne.symm hs]
        rw[if_neg hs,hv0,hve]
     simp_rw[heq];exact hbo a1r.toNat _ (le_of_lt hb.1) hb.2
    | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 45 | 46 | 47 | 48=>
     simp[zStep,vStep,v8,hbt,hve]
    | tid+49=>simp at hd
   have hbj:∀ {α:Type} (L:List α) (f g:α→ℚ),(L.map f).sum+(L.map g).sum=(L.map fun x=>f x+g x).sum:=fun L f g=>by
    induction L with | nil=>simp | cons _ _ ih=>simp only[qmc,qsc];linarith
   have hce:∀ (dsL:List Nat) (rs':List (Nat×Int×Int×Int)),
    (dsL.map fun ds=>(rs'.map fun r=>zEval (aLo+ds) (zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) r)+vEval (aLo+ds) (fun x=>vStep (aLo+ds) x 0 r)).sum).sum=
    (rs'.map fun r=>(dsL.map fun ds=>zEval (aLo+ds) (zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) r)+vEval (aLo+ds) (fun x=>vStep (aLo+ds) x 0 r)).sum).sum:=by
    intro dsL rs';induction dsL with
    | nil=>
     simp only[qmn,qsn];induction rs' with | nil=>rfl | cons _ _ ihr=>simp only[qmc,qsc,za0];exact ihr
    | cons ds tl ih=>
     simp only[qmc,qsc,ih];exact hbj rs' _ _
   intro rs hrs;have hrew:∀ ds:Nat,zEval (aLo+ds) (vS rs (aLo+ds))+vEval (aLo+ds) (fun x=>vB rs C.n (aLo+ds) x)=
    (rs.map fun r=>zEval (aLo+ds) (zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) r)+vEval (aLo+ds) (fun x=>vStep (aLo+ds) x 0 r)).sum:=by
    intro ds
    have hz:zEval (aLo+ds) (vS rs (aLo+ds))=(rs.map fun r=>zEval (aLo+ds) (zStep (aLo+ds) (0,0,0,0,0,0,0,0,0) r)).sum:=by
     unfold vS;have h:=hbl rs (aLo+ds) (0,0,0,0,0,0,0,0,0);rw[show zEval (aLo+ds) (0,0,0,0,0,0,0,0,0)=0 by simp[zEval],za0] at h;exact h
    have hv:vEval (aLo+ds) (fun x=>vB rs C.n (aLo+ds) x)=(rs.map fun r=>vEval (aLo+ds) (fun x=>vStep (aLo+ds) x 0 r)).sum:=by
     dsimp only[vEval];have h1v:∀ (xs:List Nat),(xs.map fun x=>(vB rs C.n (aLo+ds) x:ℚ)*V.v (aLo+ds) x).sum=
      (rs.map fun r=>(xs.map fun x=>(vStep (aLo+ds) x 0 r:ℚ)*V.v (aLo+ds) x).sum).sum:=fun xs=>by
      induction xs with | nil=>simp | cons x xtl ihx=>
       simp only[qmc,qsc,ihx]
       have hvc:(vB rs C.n (aLo+ds) x:ℚ)=(rs.map fun r=>(vStep (aLo+ds) x 0 r:ℚ)).sum:=by
        have:=hbm rs (aLo+ds) x 0;unfold vB;rw[this,Int.zero_add]
        have hcs:∀ (ls:List (Nat×Int×Int×Int)),((ls.map fun r=>vStep (aLo+ds) x 0 r).sum:ℚ)=(ls.map fun r=>(vStep (aLo+ds) x 0 r:ℚ)).sum:=fun ls=>by
         induction ls with | nil=>simp | cons _ _ ih=>simp[ih,Int.cast_add]
        exact hcs rs
       rw[hvc]
       have hdm:∀ (rs':List (Nat×Int×Int×Int)),(rs'.map fun r=>(vStep (aLo+ds) x 0 r:ℚ)).sum*V.v (aLo+ds) x=(rs'.map fun r=>(vStep (aLo+ds) x 0 r:ℚ)*V.v (aLo+ds) x).sum:=fun rs' =>by
        induction rs' with | nil=>simp | cons _ _ ihr=>simp only[qmc,qsc,add_mul,ihr]
       rw[hdm];exact hbj rs _ _
     exact h1v _
    rw[hz,hv];exact hbj rs _ _
   simp_rw[hrew];rw[hce];refine congrArg List.sum (mcl fun r hr=>h1 r (hrs r hr))
  exact hbn C.rows hrows
 exact hbg.trans_eq hbh
theorem cU {V:MedVars} {C:cD} {D:Int} (hchk:cC C D=true)
 (hn:V.n=C.n) (hn2:2≤ C.n) (hn99:C.n≤99) (hh:V.hFix=C.hFix) (hu:V.uWin=C.uWin)
 (hF:mF V):False:=by
 unfold cC at hchk;rcases hfold:C.rows.foldl (fun (ok,pv) r=>
  let (ok',L',R'):=vU (vi C.n) C.n C.hFix D r pv
  (ok && ok',L',R')) (true,[],[]) with ⟨ok1,L1,R1⟩
 rcases hexp:wz C.n D L1 (wi R1) with ⟨ok2,L2⟩;rcases hlb:ws C.n D (wi ((List.range (vr C.n+1 - vk C.n C.uWin)).foldl (fun acc ds=>
  let s:=vk C.n C.uWin+ds;let mz:=vt C.rows C.n (vk C.n C.uWin) s
  if mz== 0 then acc else addK (uKey s) (va D mz 1 (2*C.n)) acc) L2)) with ⟨ok3,lb⟩
 simp only[hfold,hexp,hlb,qba,dq] at hchk;rcases hchk with ⟨⟨⟨⟨⟨⟨hok1,hok2⟩,hok3⟩,hok2n⟩,hrows_b⟩,hlb_pos⟩,hDpos⟩;have b:=List.all_eq_true.mp hrows_b
 have c:D≠0:=by omega
 have h1:(lb:ℚ)≤ v6 (v4 V) ((List.range (vr C.n+1 - vk C.n C.uWin)).foldl (fun acc ds=>
  let s:=vk C.n C.uWin+ds;let mz:=vt C.rows C.n (vk C.n C.uWin) s
  if mz== 0 then acc else addK (uKey s) (va D mz 1 (2*C.n)) acc) L2):=by
  have h1:=zad hF D _ (by rw[hn,hlb];exact hok3)
  rw[hn,hlb] at h1;rw[wS] at h1;exact h1
 have h2:v6 (v4 V) ((List.range (vr C.n+1 - vk C.n C.uWin)).foldl (fun acc ds=>
  let s:=vk C.n C.uWin+ds;let mz:=vt C.rows C.n (vk C.n C.uWin) s
  if mz== 0 then acc else addK (uKey s) (va D mz 1 (2*C.n)) acc) L2)=
  v6 (v4 V) L2+((List.range (vr C.n+1 - vk C.n C.uWin)).map fun ds=>
   let s:=vk C.n C.uWin+ds;let mz:=vt C.rows C.n (vk C.n C.uWin) s
   if mz== 0 then (0:ℚ) else (va D mz 1 (2*C.n):ℚ)*V.U s).sum:=by
  have aux:∀ (dsL:List Nat) (acc:List (Nat×Int)),(∀ ds∈dsL,vk C.n C.uWin+ds<100)→
   v6 (v4 V) (dsL.foldl (fun a ds=>
    let s:=vk C.n C.uWin+ds;let mz:=vt C.rows C.n (vk C.n C.uWin) s
    if mz== 0 then a else addK (uKey s) (va D mz 1 (2*C.n)) a) acc)=
   v6 (v4 V) acc+(dsL.map fun ds=>
    let s:=vk C.n C.uWin+ds;let mz:=vt C.rows C.n (vk C.n C.uWin) s
    if mz== 0 then (0:ℚ) else (va D mz 1 (2*C.n):ℚ)*V.U s).sum:=by
   intro dsL;induction dsL with | nil=>intro _ _;simp | cons ds tl ih=>
    intro acc hlt;simp only[lfc,qmc,qsc]
    have hs:=hlt ds (by simp);have e:∀ d∈tl,vk C.n C.uWin+d<100:=fun d hd=>hlt d (by simp[hd])
    split_ifs
    · rw[ih acc e];ring
    · rw[ih _ e,vl,wl V hs];ring
  exact aux _ L2 (fun ds hds=>by have:=List.mem_range.mp hds;unfold vr at this;omega)
 have h3:v6 (v4 V) L2=v6 (v4 V) L1+v6 (vn V) R1:=by
  have he:=zaa V D L1 (wi R1) (by rw[hn,hexp];exact hok2)
  rw[hn,hexp] at he;rw[wS] at he;exact he
 have h4:v6 (v4 V) L1+v6 (vn V) R1+
  (D:ℚ)*(C.rows.map fun r=>(r.2.2.2:ℚ)*v8 V r.1 r.2.1).sum=
  (D:ℚ)*(C.rows.map fun r=>(r.2.2.2:ℚ)*v5 V r.1 r.2.1 r.2.2.1).sum:=by
  have aux:∀ (rs:List (Nat×Int×Int×Int)) (ok0:Bool) (L R:List (Nat×Int)),
   (∀ r∈rs,vw C.n C.hFix C.uWin r=true)→
   (rs.foldl (fun (ok,pv) r=>
    let (ok',L',R'):=vU (vi C.n) C.n C.hFix D r pv
    (ok && ok',L',R')) (ok0,L,R)).1=true→
   let res:=(rs.foldl (fun (ok,pv) r=>
    let (ok',L',R'):=vU (vi C.n) C.n C.hFix D r pv
    (ok && ok',L',R')) (ok0,L,R)).2
   v6 (v4 V) res.1+v6 (vn V) res.2+(D:ℚ)*(rs.map fun r=>(r.2.2.2:ℚ)*v8 V r.1 r.2.1).sum=
   v6 (v4 V) L+v6 (vn V) R+(D:ℚ)*(rs.map fun r=>(r.2.2.2:ℚ)*v5 V r.1 r.2.1 r.2.2.1).sum:=by
   intro rs;induction rs with | nil=>intro _ _ _ _ _;simp | cons r tl ih=>
    intro ok0 L R hrs hok';simp only[lfc,qmc,qsc] at hok' ⊢
    have f:(vU (vi C.n) C.n C.hFix D r (L,R)).1=true:=by
     have g:∀ (zs:List (Nat×Int×Int×Int)) (p:Bool×List (Nat×Int)×List (Nat×Int)),
      (zs.foldl (fun (ok,pv) r' =>let (ok',L',R'):=vU (vi C.n) C.n C.hFix D r' pv;(ok && ok',L',R')) p).1=true→ p.1=true:=by
      intro zs;induction zs with | nil=>intro _ hp;exact hp | cons z zs ihz=>
       intro p hp;simp only[lfc] at hp;exact (qba .. |>.mp (ihz _ hp)).1
     exact (qba .. |>.mp (g tl _ hok')).2
    have hih:=ih _ _ _ (fun x hx=>hrs x (by simp[hx])) hok'
    have hs:=za9 V (by omega) D c r (by rw[hn,hh,hu];exact hrs r (by simp)) L R (by rw[hn,hh];exact f)
    rw[hn,hh] at hs;linarith
  have h0:=aux C.rows true [] [] b (by rw[hfold];exact hok1)
  simp only[hfold,v6,qmn,qsn,za0] at h0;exact h0
 have h5:(C.rows.map fun r=>(r.2.2.2:ℚ)*v5 V r.1 r.2.1 r.2.2.1).sum≤0:=by
  have h:∀ (L:List (Nat×Int×Int×Int)),(∀ r∈L,(r.2.2.2:ℚ)*v5 V r.1 r.2.1 r.2.2.1≤0)→
   (L.map fun r=>(r.2.2.2:ℚ)*v5 V r.1 r.2.1 r.2.2.1).sum≤0:=fun L hL=>by
   induction L with | nil=>simp | cons r tl ih=>
    simp only[qmc,qsc];exact add_nonpos (hL r (by simp)) (ih fun x hx=>hL x (by simp[hx]))
  refine h C.rows fun r hr=>?_;have j:=b r hr
  have k:vw V.n V.hFix V.uWin (r.1,r.2.1,r.2.2.1,0)=true:=by
   unfold vw at j ⊢;dsimp only at j ⊢;simp only[qba] at j ⊢
   refine ⟨⟨?_,by rw[hn,hh,hu];exact j.1.2⟩,j.2⟩;simp only[qbot,dq];right;omega
  have l:=hF.2.2.2.2.2.2.2.2.2.2 r.1 r.2.1 r.2.2.1 k;unfold vw at j;dsimp only at j;simp only[qba,qbot,dq] at j;rcases j.1.1 with heq | hnn
  · rw[if_pos heq] at l;rw[l,mul_zero]
  · by_cases o:vd r.1=true
    · rw[if_pos o] at l;rw[l,mul_zero]
    · rw[if_neg o] at l;exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hnn) l
 have hZ:=zae hF C D hDpos hok2n hn hn2 hn99 hu b
 have m:(0:ℚ)<(D:ℚ):=by positivity
 have hlb_pos_q:(0:ℚ)<(lb:ℚ):=by exact_mod_cast hlb_pos
 have hrow_le0:(D:ℚ)*(C.rows.map fun r=>(r.2.2.2:ℚ)*v5 V r.1 r.2.1 r.2.2.1).sum≤0:=
  mul_nonpos_of_nonneg_of_nonpos (le_of_lt m) h5
 linarith
def cert_36 : cD := decCert 36 2 5 0 78 0x30e4002c2e339c002a2e01da8000282e01e69000262e01f3d400242e38fa00222e6dfa00202e12c2001c2e18ade200202d0880ae001c2d4ffa00242c7a898000242b45f600222c71a0c400222b40d000202c68aea800202b2e86001e2c4a97be001e2b17f8001c2c20ff96001c2b0196e200242602adc300242903c4a600242501bc8a00222604b49d00222908e8bc00222501bdda00202604b98d00202908f29a00202571a6001e284bc4001e2701cb98001e2605f3ab001e2a07db9d001e291e96ec001e2502b5be001c28018d9a001c270192a0001c260cc7ab001c2a07b0a7001c292998a8001c252eb4001a285ce8001a2701b9d2001a2604dba7001a2a098899001a2920ff96001a253ee6d4002424069bbc00000701e394000008099da20000210f9400021701b4b400021676a202001364f8860000150394000017038daa0000163cc8000a1e0ef0000a1f0ce6000a1c0496fe0a01133cdc00081e369800081c0499a808011301d5fc00061c3cdc00061a0499a806011306bdca00041c3cdc00041a0499a804011367d99600021b3cdc00021a0499a80201136ffde00000193cdc00031a0499a803011306c5b30000111dfbb4000010
def cert_37 : cD := decCert 37 2 5 0 83 0x10d3b6002a2e11c3cc00282e13d9b200262e0e8fe800242e0b88d600202e0482dc001e2e7088001c2e15c4da00242d02cd84b000202d038bf000262c04ed99fa00262b068d8800242c09c4da8000242b05a79400222c08e7a08800222b04f0d000202c088a8bb800202b0391e8001e2c0597dbde001e2b01b492001c2c01dbec90001c2b05eac00026260bd4ff00262911bfc20026250ce1bc00242619e9f70024292799b60024250fc9d40022262edcfb0022295db9f80022250fc3b80020262ecaa70020295d94d20020250bceb2001e2807def8001e2710c8ee001e264db5a5001e2a58b59b001e2902f2afd8001e251c8084001c280eaee6001c270cf3d8001c26018e98ed001c2a54ddd5001c2903bbefd0001c2507ed80001a2807ed80001a2707ed80001a2636fb83001a2a36fb83001a2901dbec90001a2504fed9bc00242442dfa20000070e968400000868a8c20000210196fa0002170dedae00021608da9002001308bc88c2000015208c00001721a6ec00001604e8d4000a1e6a86000a1f018f96000a1c288c960a011304e8d400081e6a8600081f04d6ca00081c288c9608011312a6b400061c04e9e200061a289cde06011346cfac00041c04e9e200041a289cde04011308e9f5ca00021b04e9e200021a289cde02011309b1def400001904e9e200031a289cde03011346a6d500001102c1c7d2000010
def cert_38 : cD := decCert 38 2 5 0 74 0x1193da00282e128dd800262e18ddaa00242e0ebbba00222e06a5c000202e01dcfa001e2e02c5f6b800242d05a1d800262c09c4da8000262b05878800242c08f388a200242b04e7f400222c08979a9600222b03cef600202c0691a8cc00202b0285dc001e2c039ca9f6001e2b07fe940026260ffca700262917faba0026250dcdd000242628e8ef00242951d1de0024250fa7d80022262df7850022295bee8a0022250495a60020280495a600202710c8bc00202625bfdb00202a4ad99b0020290285f1ca0020251399ec001e2809d4a8001e270bd2d4001e266a81e7001e2a47cae9001e2902f4fed6001e2518fed4001c280cbfaa001c27069fd6001c26018398fb001c2a44dca7001c29039ca9f6001c2504eeaa9e0026243ee3c600000716d6b400000856e48000002101a19a0002170fcd8c0002160a93be02001307f9d0b20000151f820000171fa3da000016059daa000a1e7dd4000a1c2e8baa0a0113059daa00081e0497b800081c2e8baa08011310cad800061c059daa00061a2e8baa060113409e9000041c059daa00041a2e8baa0401130883e28e00021b059daa00021a2e8baa02011308e8c4c8000019059daa00031a2e8baa03011341fda900001102adfcac000010
def cert_39 : cD := decCert 39 2 5 0 81 0x12d6a600282e20aeda00262e15f7c200242e0cb0f800222e05b7b800202e01d1f6001e2e02e2e7c400262d02d5ae00282c04fae6b000282b04f28000262c09c4da8000262b0584ba00242c08e4caec00242b04cfaa00222c0885c6aa00222b03c79000202c0696e68400202b02b284001e2c03ee97a4001e2b0485f6002826088beb0028290c91e00028250a968a0026261ec29f0026293d84c00026251082c40024263087c9002429608f940024250febb60022262fc2a10022295f84c2002225069bbc00202803dda40020270ef7c40020262aa19300202a3fb8fb00202901eee0a60020250ef6de001e2807bbae001e270be5d4001e26528d81001e2a3cf491001e2902a8cee0001e2501cdce001c2805fcb2001c2715f6c6001c262785c1001c2a0188b08d001c2903ee97a4001c250586f8900026243ec7d80000077ca20000227dfae60000215a8c00021708c4a600021605ebcc02001308aafbe40000151fe000001720e48200001602e882000a1e1299d0000a1f01a0f8000a1c17d4fa0a011302e88200081e1299d000081f04fd9200081c17d4fa08011312f98800061c0380a400061a1ac0fa06011349b8ae00041c0380a400041a1ac0fa040113099785d200021b0380a400021a1ac0fa020113099eefca0000190380a400031a1ac0fa0301134598d900001102bcc1ae000010
def cert_40 : cD := decCert 40 2 5 0 79 0x7ca600322e04c7ac00302e0af8ea002e2e0fedf0002c2e10d3ae002a2e11c3c400282e0597b200262e5ca19200242d0187f98400222d51c28600202d17a780001e2d05848e00282c09c4da8000282b04c5ce00262c0986d78000262b04a7bc00242c08c6e8b000242b03dbac00222c078be1be00222b01d9b800202c02feebf000202b08b8ba00282610f0f300282919a9ae0028250aab960026261f81bf0026293e83800026250ad2b80024261ff7a70024293feed000242512daa60022264ae99300222901bb86f400222512f7de0020280bae9e0020270c90b60020260180e1b100202a5cb6a5002029048cf5cc00202504e0d2001e2807b6a0001e270bdbf8001e2639e1f7001e2a58efa3001e2902feebf0001e2504ef81d60028243c998c00000701b5ec00000868f1ee000021719200021709bb9000021607ce9402001307f5b0b200001512e00000171ecbd000001602f8b8000a1e4d8bda000a1f019de2000a1c1694e40a011302f8b800081e20ddae00081d2caeac00081f04c9d800081c1694e408011311acd800061c03df9e00061a229ace06011342d0e800041c03df9e00041a229ace04011308aa8d8800021b03df9e00021a229ace02011308a5849a00001938dcb600001803df9e00031a229ace0301134086bd00001102aae0c8000010
def cert_41 : cD := decCert 41 2 5 0 80 0x9cfd000302e0a87ce002e2e11c8b6002c2e12b8ea002a2e0cc19600282e09addc00262e0790ee00222e02cd8000202e0193c9a600262d01dda7b400222d02c6dc002a2c04fad6da002a2b04d4e000282c09c2c7f600282b04b6ca00262c0980f99c00262b03e7f200242c088ceafe00242b0480ca00222c07b19bb400222b03bc8200202c05f7ad8600202b04a488002a2608c88d002a290cec96002a250acdce0028261fe8e90028293fd1d40028250af7e400262620e7ad00262941ceda0026250cbb840024262fdc8d002429748e9e0024250fa2cc0022262de7e30022295bcfca00222508d5e800202803d7e40020270ce7d60020262ee9f300202a2c869f00202901b9eeae00202501aaa2001e2803fee4001e2721bff4001e261bf7bd001e2a01d0fd81001e2905f7ad86001e250587c2f00028242ba8c000000706e6f40000220199d39200002127be00021703c4a400021602a1d602001308968ed00000151e92000017208fd6000016019cb4000a1e01b0b8000a1c0ab1840a011301bbf600081e0fe19600081f05a1f000081c07f5ee08011313d8ae00061c019cb400061a0ab1840601134ca5d000041c019cb400041a0ab18404011309c4da8000021b019cb400021a0ab1840201130987a1ae000019019cb400031a0ab18403011343ee9700001102b698d6000010
def cert_42 : cD := decCert 42 2 5 0 78 0x1918800342e01978e00322e019dd800302e01a4ec002e2e0ff6c0002c2e10dcb8002a2e16889e00282e0cccf800262e04fb8800242e02b28dfe00282d1caad400202d04a792002a2c09c4da80002a2b04aae200282c0984baa800282b048cf600262c08c2ebd400262b03b6da00242c07c4ee9800242b01e6a200222c03adb18200222b05ffd6002a260bffab002a2911ff80002a250adace002826208feb002829409fd80028250af7e400262620e7a900262941ced40026250cccc600242632b2970024297dfdbe0024251381a40022280bb3fc0022270d9ab00022260181a2ad00222a60d2fd0022290497bd9600222504c2b8002028078f9c0020270badf60020263bea9d00202a5d88e500202903adb18200202504ebacc0002a2439c88c00000709e6aa0000086286cc0000210183c20002170b8c9600021609b2f00200130883cba60000150de20000171ee5ce00001603a5aa000a1e01c4f0000a1d61a0fe000a1f019dbe000a1c1a94e20a011304a98600081e04b2e000081c29ccd6080113118cd200061c04a98600061a29ccd606011341cabc00041c04a98600041a29ccd60401130899a7b200021b04a98600021a29ccd6020113089ba7ec0000194fbfe800001804a98600031a29ccd603011340a8ed00001102ae8ece000010
def cert_43 : cD := decCert 43 2 5 0 83 0x5ac000362e5e9000342e08ef9000322e0fbaa200302e109498002e2e10f6d6002c2e0be5dc002a2e01ded400282e0490b600242e018ed1b400262d01c2b9dc00242d12b18c00202d0294fe002c2c04f48cf0002c2b0484ee002a2c09c4da80002a2b049df400282c0980fbbe00282b03ff8a00262c08bcafcc00262b03a8bc00242c07baa3c800242b01b4d600222c038191f800222b0381e8002c260683cf002c290985b8002c2507b69a002a2616a2cb002a292cc598002a250ba58c00282621efa100282943dec20028250bb7a800262622a5f700262944cbf00026250d819a0024263484e700242901828c8400242515ef900022280b9da600222709baee0022260190e5fd00222a56a5c300222904b991d00022250490c600202806b7880020270a8f880020263697c900202a539b87002029038191f800202504fd92a8002a243dc9f60000070397d80000086dce0002170aece600021607aa9a02001307fdaf8c000015148a0000171ef7fc00001603c5c8000a1e08b2b6000a1f0193d8000a1c1fd3840a011303c5c800081e08b2b600081f04caf400081c1fd38408011311cc8800061c03d0e200061a20faf406011343d6c400041c03d0e200041a20faf404011308bae8c000021b03d0e200021a20faf402011308bc9ab20000192afa9800001803d0e200031a20faf403011341819100001102adad86000010
def cert_44 : cD := decCert 44 2 5 0 74 0xfbb86002e2e1099a4002c2e16cae8002a2e0e909000282e06bfc000262e01c4cc00242e02d492fe002a2d0491c8002c2c09c4da80002c2b03e8a4002a2c0996f6d0002a2b03fdd600282c08d2c38000282b03a8ba00262c07d0b7cc00262b01bad000242c0398f48800242b06a9f4002c260cd3e7002c2912fddc002c2507d0c8002a2616f1d7002a292de3b0002a250bb3a20028262299e700282944b3d00028250d81920026263484c700262901828bb600262512bbe4002428099df20024270acaf20024260181a2bd00242a58c18300242904b7c3c400242503f48c0022280699c800222709fd9c00222636a7f300222a55acb50022290398f48800222504ebebee002c243ce99400000703b9fe00000864dfcc0000210186c80002170db49c0002160a888a020013089793be00001511af8a0000141f87900000160487b6000a1e20e7c6000a1f019bf4000a1c26f7880a01130487b600081e20e7c600081f04daca00081c26f78808011311d2c000061c04b39400061a2c879e06011342e4dc00041c04b39400041a2c879e04011308accbca00021b04b39400021a2c879e02011307e8a89600001901a2b09c00001804b39400031a2c879e03011340a7e900001102b694b0000010
def cert_45 : cD := decCert 45 2 5 0 78 0x10d0ae002e2e1cfbba002c2e13f894002a2e0c90e200282e05b5d000262e01a0d800242e02ede886002c2d028ade002e2c04f4e9a4002e2b03f084002c2c09c4da80002c2b03de98002a2c09949ec4002a2b03f18a00282c08ccf8a200282b039bc200262c07c6ecf200262b01b78600242c0393d3ec00242b0397f8002e2606afef002e2909c7e8002e2507e088002c2617a097002c292ec0b0002c250889f4002a26189ddd002a2930bbbc002a250bf18600282623d38f00282947a6a20028250db4ac00262635d1ab00262901868bae00262512c3ae00242809a1d60024270abfde0024260181d7bf00242a5789a300242904b3998600242503f7da0022280696aa00222709e7820022263696eb00222a5488f90022290393d3ec00222504feb18c002c243aab9200000701bede0000226d9a0002170af2cc00021607dc8c02001308c49e9c00001503aa00001720a0fc00001603b8c0000a1e1090ca000a1f01a996000a1c1fdf8e0a011303f4fe00081e2eaf8c00081f0591a000081c1b82ac08011312f1aa00061c03ce8200061a22a1da06011347d9c000041c03ce8200041a22a1da04011308fb988000021b03ce8200021a22a1da02011308aae6e80000190181bef200001803ce8200031a22a1da030113438bf300001102bfabfc000010
def cert_46 : cD := decCert 46 2 5 0 75 0xf9bc000302e0ff482002e2e168dc0002c2e0ddea4002a2e06e4f000282e01dfd600262e02ddf8aa002c2d03fdc2002e2c09c4da80002e2b03d498002c2c0995a092002c2b03c298002a2c08e498d6002a2b039c9600282c07ddf2a400282b01c7b400262c03d698cc00262b06d198002e260da2af002e2913f3c6002e2507f4a8002c2617dcf5002c292fb9ee002c250896ca002a2618c3dd002a293187bc002a250db78600282635dc930028290186a6b20028250a8ec000262807caf00026270cc3d00026265b82bf00262a5fcfdd0026290487d9d800262503f0e6002428069ad40024270a8af40024263a9aa100242a5ca9d500242903d698cc00242504eca6e4002e242adaca00000705b8960000227daf8800002171b60002170781d800021608f4b602001307ecaaac0000150182f39e0000141fead800001601ca96000a1e0198b4f0000a1d328dba000a1f01b3da000a1c06f5a40a01130191ea00081e01e48ad000081d24e7b000081f04e8f000081c13b5c400061c03d89800061a26c7d206011348ac9600041c03d89800041a26c7d20401130985c2e000021b03d89800021a26c7d202011307bfea8a000019028dc7bc0000180288f2800003180191ea00031a41e4e100001102c7b0ac000010
def cert_47 : cD := decCert 47 2 5 0 79 0x8b0b800362e0ebb8000342e0f889000322e0fdbfc00302e0b9bf2002e2e01bc94002c2e05a58000282e0197d400262e018fd7e0002a2d01d9ebb000282d01e89c00302c04f6fcda00302b03dce2002e2c09c4da80002e2b03caea002c2c0992d9f0002c2b0390fe002a2c08b2ebcc002a2b0380b600282c07ae91ae00282b01a18e00262c02f6d0fe00262b02adf000302604dbe10030290789d20030250886ec002e261894c3002e2930a988002e2508aad8002c26198087002c29328090002c2509cb84002a2626ac8d002a295feea4002a250da2d0002826358abf0028290184da9e00282511f7a000262808cf820026270887f40026260183acf700262a4bf1ed00262904b7c0b00026250393a600242804fdea00242707fec20024262ee9d300242a49ae8700242902f6d0fe00242504fe86ac002e2433ffc200000702a8cc0000227aec0002170c9ac800021608d28202001308edd89a00001401c1860000171d8ed000001603e998000a1e01b3c6000a1c25f2960a01130599ba00081c03e99800081a25f29608011313b7e400061c03e99800061a25f29606011348c6d400041c03e99800041a25f2960401130988eabc00021b03e99800021a25f29602011307ddfda800001901f09e9e00001803e99800031a25f29603011342c8b500001102c7e2d8000010
def cert_48 : cD := decCert 48 2 5 0 75 0x6ea18600362e72d5c800342e77b99000322e01b09ad600302e58eed2002e2e43c4d6002a2e13d7fc00282e04d1859400302d16b2db98002a2d2195f600302c5faf848000302b2390c8002e2c5bc582d0002e2b21dcfc002c2c57cdcbfa002c2b1daad0002a2c509296b6002a2b10c79400282c2c8381c800282b37a4c600302601a5edcf00302902cbdb9e00302551d5c8002e2601f580d7002e2903ea81b0002e2553f3e4002c2601fbdbab002c2903f7b6d6002c255fc5ae002a2602fe95b5002a2907bbb5c4002a253bd4f40028282cdfd8002827018797fa00282604c5dbed00282a07b0b5ed002829248f94ee00282529a2d000262843afe20026276df7fa0026260595b1b900262a08a29bf70026292c8381c800262530fdafd000302402afab9a00000750cd820000220aecf9fe00002107a2fe000217309fb40002164aef9e02001358f6c1b20000140dfbfc000017029d9aba00001608a98c000a1e0de4d8b8000a1d02b0dfe4000a1f0ed5ae000a1c1e9da400081e36f9fe00081c02c2a5fc0801131e9da400061e01c7a5c800061c02c2a5fc06011305e0e8ce00041c1e9da400041a02c2a5fc0401135c8d89d000021b1e9da400021a02c2a5fc02011347a7bcc000001918cd82c80000181e9da400031a02c2a5fc0301130586decf00001119c2bc8e000010
def cert_49 : cD := decCert 49 2 5 0 83 0x25c5d4003a2e26f7d200382e28b7aa00362e018efaf800342e0194f5b200322e68d0a400302e01848c8a002e2e3b81d0002c2e0ce3f600282e13dae392002e2d089b9eb200282d11aac200322c30e3ac8400322b20d2b200302c5faf848000302b1fe4b4002e2c5cbcc282002e2b1eb18a002c2c54def196002c2b1bdfdc002a2c4da0a9a0002a2b0cdcb400282c2288859000282b18cbf40032263197e700322949e3dc0032253af3fc00302601b0dbf100302902e1b7e20030253de0aa002e2601b9a0fd002e2902f2c1fe002e2562fba4002c26038bed91002c2907ddd0ee002c255fedcc002a2602ffb6ad002a2907bec7f6002a25018281b80028284e80ee0028275ccba600282608c48c8f00282a06c6b2b30028292b98a49000282520959000262833e0b200262753bcb20026260481a6d900262a06abacd30026292288859000262531ad8fde00302403ec83bc0000070cbadc00002209808ade00002108e3ca0002175dfcd800021657a1c00200134dbd84e800001506e1b4ca00001402b38ac400001619e88c000a1e02a2aba8000a1d05f3f2e6000a1f0e94a8000a1c01d796e00a011330dfca00081c24db8a00081a02fad3ba08011301b7c69400061c24db8a00061a02fad3ba06011305b08fae00041c24db8a00041a02fad3ba0401135681f5de00021b24db8a00021a02fad3ba0201134ac9a68800001910f6efe400001824db8a00031a02fad3ba03011304fcca8700001118b19cd8000010
def cert_50 : cD := decCert 50 2 5 0 74 0x28086003c2e028998003a2e02938200382e029dcc00362e02a98200342e1b9bc400322e1383d400302e0bb9dc002e2e04ff94002c2e02a9c9e400322d3a819e00282d0399be00322c09c4da8000322b038efa00302c09a0afb800302b0383d4002e2c08fac5ce002e2b02f0c8002c2c0897899c002c2b02a7d2002a2c06f5b294002a2b05e2f600322611a8df00322922d1c000322506878c0030261295a300302924aac800302506a6fc002e2612f4f3002e2925e9e8002e2509f99e002c2627e4f9002c2963bcb2002c250ae3d6002a2635f2ad002a2901a1d78a002a2502979200282806c5b600282713d0a00028263d87ef00282a01b0d29900282906f5b29400282504f3d5e00032240de5fe0000070e8b9200002201a5a9c6000021258000021701f5a600021602f6cc02001307aa858a0000150198bdf00000141ea5d40000162eb6000a1e44dab2000a1d0c9d9e000a1f01ceb0000a1c019aaa00081e05e4f800081c0cd2d808011314b2d800061c019aaa00061a0cd2d80601134bcece00041c019aaa00041a0cd2d804011309b9e9e800021b019aaa00021a0cd2d8020113078481fa0000190296b9be000018019aaa00031a0cd2d80301133ed2fb00001102b9d9c8000010
def cert_51 : cD := decCert 51 2 5 0 84 0x8a18c003e2e08c5c6003c2e53befe003a2e56cae600382e59f58800362e0192ebce00342e019ec1b000322e4af7bc00302e29cb90002c2e0ab59edc00322d10aa82cc002c2d01f7e0fa00282d10e1fe00342c30e8b1fa00342b1fbf9c00322c5faf848000322b1ecfd400302c5cb0c8b200302b1bc1e4002e2c56d790b2002e2b1ba2f0002c2c4ef38be6002c2b0bcdc2002a2c23b5c9e4002a2b19e5c200342633cb850034294db0c80034253d988a00322601b7c89d00322902ef90be0032253fdfa200302601bf9de700302902febbce00302548f8e6002e2602a3e399002e2905d9b880002e2563cda2002c26038eb583002c2907e484cc002c256ca388002a2840fbb8002a2759c2ec002a2607cebbc3002a2a06c5b2ed002a292bbdc282002a251ececa002828318a800028274ff7a400282603fd80e500282a06ab9da100282923b5c9e400282531b5e2c40032240392a6ee00000738babe0000220a82cbb400002108c4a4000217599d9000021657e8a202001358f2a2b60000140dfaec000017029db6a200001617aed6000a1e03e4add4000a1d05adcab8000a1f0fc2d4000a1c01c39fc40a011323c6ca00081e35b0e600081c02fa86a408011301c39d9c00061c23c6ca00061a02fa86a406011305d29ba200041c23c6ca00041a02fa86a40401135aa3b4ac00021b23c6ca00021a02fa86a402011347dcbffe000019189398ba00001823c6ca00031a02fa86a40301130588b3e900001119c1c382000010
def cert_52 : cD := decCert 52 2 5 0 69 0x1ceace00342e14f9f600322e0dd5c200302e07bae2002e2e02faaa002c2e02e8b4ca00342d0385e400342c09b3bafe00342b02fb9c00322c098ebac600322b02f08400302c08e892d000302b02c9b4002e2c089fdab4002e2b029ea4002c2c06fae8ec002c2b05f5a600342611dff100342923bfe40034250695b400322612c09b0032292580ba00322506b1a80030261393f900302926a7f6003025079f9c002e261cfcf1002e2948b89c002e250aff84002c2636fb97002c2901a4f1c8002c2506ad82002a2809c3c2002a270ea5a4002a26679bb7002a2a0198b8a1002a2906fae8ec002a2504ebbdb200342412ada80000070dc984000022019cbdb000002146ea00021703d6de00021605dbdc0200130983958200001401ab9c0000171cc0d40000165596000a1e0186fc98000a1d16b2dc000a1f01d0c8000a1c559600081e019daef600081d05c9f800081c14e78c00061c02a6fe00061a18cbaa0601134ca5d000041c02a6fe00041a18cbaa04011309c4da8000021b02a6fe00021a18cbaa02011306eecd9200001902ea96ac00001802a6fe00031a18cbaa03011340b5c700001102c9f0fe000010
def cert_53 : cD := decCert 53 2 5 0 76 0x185d6f6003a2e018ad0d400382e018ffb9200362e69a0a200342e1c8cf600322e72dcf200302e3ebd82002e2e1894be002c2e1d9f81ea00302d0ed3c800362c30c4e7de00362b1bedc800342c5faf848000342b1dc59400322c5ca5b5ae00322b1abcb600302c56bca3b200302b18e1a4002e2c50dadf88002e2b15b1b4002c2c43e2b5da002c2b13c4e00036262789bf0036293acea20036252e99d0003426018acced003429029599dc00342541cd8e00322601c4e7a70032290389ced20032254ac1e600302602aa879700302905e991fc00302549e0b8002e2602a781dd002e2905e1c4ac002e256eb5fa002c2604a88de3002c290cf8a9ae002c253486b2002a285582e0002a27018b8e84002a26079bf7dd002a2a0bcbf2db002a2943e2b5da002a2530ffb5fe00342401ddbe920000070c95baae00002103f9ec0002171a99dc0002162787cc020013558697fa0000140e9886000017029688f200001605a3c0000a1e079093f6000a1d01ae848c000a1f0fbca8000a1c3894d400081c10cbe000081a01a9dbe008011301c8bfe200061c10cbe000061a01a9dbe006011305eb86cc00041c10cbe000041a01a9dbe00401135db0e9c400021b10cbe000021a01a9dbe0020113498784c0000019138b96c400001810cbe000031a01a9dbe003011304fbb6f500001118c5c7ae000010
def cert_54 : cD := decCert 54 2 5 0 71 0x6d81f4003c2e7df7a6003a2e0182cca800382e0187cfa000362e3a899e00342e49bccc00302e1ce584002e2e02ecd5b200322d18d9b78e00302d1babc400362c5faf848000362b1ae8a800342c5d90e68800342b1a9fea00322c57adf8fe00322b18cab600302c51d1ddd400302b14e1ee002e2c48a2cac2002e2b2dac8e003626018884a9003629029088d20036252fdaaa003426018f8efb003429029e9df800342549f1a800322602a7c59d00322905e2ed8a003225499caa00302602a4f1a900302905dc9ba80030254ff8e0002e26038fdbdb002e2909af9392002e2565d3e8002c2865d3e8002c2765d3e8002c260aa9c1bf002c2a0aa9c1bf002c2948a2cac2002c2530dfc6aa0036240292b3860000070ab5dc8600002107cb8200021732c68e00021650889a02001344c7abf200001512fad69600001402adc3f600001608d880000a1e0eed8ede000a1d02a4b6d8000a1f0ec9d8000a1c36a3b400081c1fc4de00081a02d6deec0801131fc4de00061e01c2a7b400061c02d6deec06011305c8b89e00041c1fc4de00041a02d6deec040113598783d600021b1fc4de00021a02d6deec0201134289c0c20000191bef99d40000181fc4de00031a02d6deec03011304ef93eb00001118fcd2de000010
def cert_55 : cD := decCert 55 2 5 0 79 0x2ed29000402e5ca2ac003e2e5fb9cc003c2e62edf8003a2e018cfebc00382e018ebeca00362e43eaca00342e1889da002e2e088ed0a400362d0aaa94b400302d0ba5f1e4002e2d0e9baa00382c30c8dca800382b1afaea00362c5faf848000362b1ab38e00342c5d828a9400342b19dd9800322c5783db8200322b1883ee00302c5190bcfe00302b149ab6002e2c47c5c5c6002e2b14baa600382628f4cb0038293daef20038252ffba0003626018ff1e1003629029fe3c20036253294a80034260196bcf500342902acf9ec0034254cd1c200322602b2c68700322905feaf920032254bc38000302602ae8c8100302905f39e8400302551e5ea002e260398fd91002e2909caf7b6002e2532e6c2002c2853c8ca002c270189d098002c2607aaf697002c2a0beeecad002c2947c5c5c6002c2531868b9a00362401bebfc40000077c90e80000220cb8a39200002104b1ac0002171d95980002162ceeec02001349c79ea60000150eaa8aa000001402b5f2b400001605b89e000a1e08a1b1d0000a1d01b4b5ea000a1f1092ce000a1c12aad200081e3aa8aa00081c01c1b49608011312aad200061e01cdf38000061c01c1b49606011305f980cc00041c12aad200041a01c1b4960401135f9089bc00021b12aad200021a01c1b496020113478cb38000001917d7ccb200001812aad200031a01c1b4960301130581f6dd000011199cbf92000010
set_option maxRecDepth 20000 in
lemma ok_cert_36:cC cert_36 310104268552109083852800=true:=rfl
set_option maxRecDepth 20000 in
lemma ok_cert_37:cC cert_37 22947715872856072205107200=true:=rfl
set_option maxRecDepth 20000 in
lemma ok_cert_38:cC cert_38 45895431745712144410214400=true:=rfl
set_option maxRecDepth 20000 in
lemma ok_cert_39:cC cert_39 91790863491424288820428800=true:=rfl
set_option maxRecDepth 20000 in
lemma ok_cert_40:cC cert_40 183581726982848577640857600=true:=rfl
set_option maxRecDepth 20000 in
lemma ok_cert_41:cC cert_41 15053701612593583366550323200=true:=rfl
set_option maxRecDepth 20000 in
lemma ok_cert_42:cC cert_42 30107403225187166733100646400=true:=rfl
set_option maxRecDepth 20000 in
lemma ok_cert_43:cC cert_43 2589236677366096339046655590400=true:=rfl
set_option maxRecDepth 20000 in
lemma ok_cert_44:cC cert_44 5178473354732192678093311180800=true:=rfl
set_option maxRecDepth 20000 in
lemma ok_cert_45:cC cert_45 10356946709464385356186622361600=true:=rfl
set_option maxRecDepth 20000 in
lemma ok_cert_46:cC cert_46 20713893418928770712373244723200=true:=rfl
set_option maxRecDepth 20000 in
lemma ok_cert_47:cC cert_47 1947105981379304446963085003980800=true:=rfl
set_option maxRecDepth 20000 in
lemma ok_cert_48:cC cert_48 3894211962758608893926170007961600=true:=rfl
set_option maxRecDepth 20000 in
lemma ok_cert_49:cC cert_49 54518967478620524514966380111462400=true:=rfl
set_option maxRecDepth 20000 in
lemma ok_cert_50:cC cert_50 109037934957241049029932760222924800=true:=rfl
set_option maxRecDepth 20000 in
lemma ok_cert_51:cC cert_51 218075869914482098059865520445849600=true:=rfl
set_option maxRecDepth 20000 in
lemma ok_cert_52:cC cert_52 436151739828964196119731040891699200=true:=rfl
set_option maxRecDepth 20000 in
lemma ok_cert_53:cC cert_53 46232084421870204788691490334520115200=true:=rfl
set_option maxRecDepth 20000 in
lemma ok_cert_54:cC cert_54 92464168843740409577382980669040230400=true:=rfl
set_option maxRecDepth 20000 in
lemma ok_cert_55:cC cert_55 184928337687480819154765961338080460800=true:=rfl
set_option maxHeartbeats 1600000 in

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R3_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 :=
by
  intro hss M _ A hA hinj hM hno4 hrange d K h f e m q o V B T hd6 hE
  rcases hrange with ⟨hlo, hhi⟩
  have : Fact (∀{N}(hN:0<N){A E:Finset (ZMod N)},E⊆A→IsValidMod A→Set.InjOn (fun x:ZMod N=>2*x) A→∀{F:Finset (Finset (ZMod N)×Finset (ZMod N))},(∀ r∈F,r.1⊆E∧r.2⊆E∧Disjoint r.1 r.2)→(∀ r∈F,∀ s∈F,r≠s→(r.1∩s.2).Nonempty∧(s.1∩r.2).Nonempty)→let w (r:Finset (ZMod N)×Finset (ZMod N)):=(1:ℚ)/2^(#r.1+#r.2);((∀ r∈F,r.1.Nonempty∨r.2.Nonempty)→∑ r∈F,(1:ℚ)/Nat.choose (#r.1+#r.2) #r.1≤1)∧∀ d,(∀ r∈F,∑ x∈r.1,x-∑ x∈r.2,x=d)→((∀ r∈F,#r.1=#r.2∧1≤#r.1)→∑ r∈F,w r<1/3)∧((∀ r∈F,#r.1=#r.2∧2≤#r.1)→#(F.filter fun r=>#r.1=2)≤3∧∑ r∈F,w r≤67/256∧∑ r∈F,w r+(3/512:ℚ)*#(F.filter fun r=>#r.1=2)≤137/512)∧((∀ r∈F,#r.1=#r.2+1∧1≤#r.2)→#(F.filter fun r=>#r.1=2∧#r.2=1)≤2∧∑ r∈F,w r≤9/32)) := ⟨hss⟩
  have hno4' : nD A := fun c x hx ⟨h2, h4, h8, hne4, hne8⟩ => by
    have h2A : 2 * x - c ∈ A := (Finset.mem_filter.mp h2).1
    have h4A : 4 * x - 3 * c ∈ A := (Finset.mem_filter.mp h4).1
    rcases hno4 c x (Finset.mem_filter.mp hx).1 h2A h4A h8 with h | h
    · exact hne4 h
    · exact hne8 h
  have hch : ∀ {α : Type _} {s t : Finset α} (_ : s = t) (hs : s.Nonempty) (ht : t.Nonempty), Classical.choose hs = Classical.choose ht := fun h _ _ => by subst h; rfl
  have hd_eq : ∀ c, dom A c = d c := fun c => Finset.ext fun x => by simp only [dom, d, Finset.mem_filter]
  have hh_eq : ∀ b a, oA A b a = h b a := fun b a => Finset.ext fun u => by simp only [oA, h, Finset.mem_filter]
  have hf_eq : ∀ b a, fE A b a = f b a := fun b a => Finset.ext fun r => by simp [fE, f]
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
      simp only [hX, eT, f, e, Finset.mem_filter, Finset.product_eq_sprod, fE]
      by_cases h1 : p ∈ r.1 <;> by_cases h2 : q ∈ r.2 <;> simp [h1, h2] <;> tauto
  have hP_eq : ∀ s z, pL A s z = A.filter fun u => ∃ W ∈ (A.erase u).powersetCard (s - 2), 2 * u + ∑ x ∈ W, x = z := fun _ _ => by ext; simp only [pL, Finset.mem_filter]
  have hY_eq : ∀ s z, tL A s z = A.filter fun u => ∃ W ∈ A.powersetCard (s - 2), u ∈ W ∧ 2 * u + ∑ x ∈ W, x = z := fun _ _ => by ext; simp only [tL, Finset.mem_filter]
  have hd6' : ∀ c : ZMod M, #(dom A c) ≤ 6 := fun c => by rw [hd_eq]; exact hd6 c
  have hE' : let c4 := (Finset.univ : Finset (ZMod M)).filter fun c => #(dom A c) = 4;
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
      (#A = 10 → 8 * #c6 + 4 * #c4 ≤ 8) ∧ (#A = 10 → #(oP A (-1) 2) + 27 * #c6 ≤ 30) := by
    rcases hE with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    dsimp only [B, V] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    simp only [← hT_eq, ← hO_eq, ← hK_eq, ← heq_f] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    refine ⟨h1, h2, h3, h4, h5, fun j hj2 hj4 => ?_, h7, h8, h9, h10, h11, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ _ => by omega, fun _ => by omega, fun _ => by omega⟩
    have hj := h6 j (by omega) (by omega)
    by_cases h2' : j = 2
    · subst h2'; simpa using hj
    · simpa [h2', show (j : ℤ) ≠ 2 by omega, show (2 : ℚ) ^ ((j : ℤ) + 2) = (2 : ℚ) ^ (j + 2) by exact_mod_cast zpow_natCast (2 : ℚ) (j + 2)] using hj
  have hS95 : let c6 := (Finset.univ : Finset (ZMod M)).filter fun c => #(dom A c) = 6;
      let B4 := #(oP A 1 4);
      let L (s a b : ℕ) := #((Finset.univ : Finset (ZMod M)).filter fun z => a ≤ #(pL A s z) ∧ b ≤ #(tL A s z));
      (#A = 10 → 4 * #c6 ≤ L 5 4 0 ∧ 10 * #c6 ≤ L 5 3 1 ∧ 8 * #c6 ≤ L 6 4 0) ∧
      (#A = 12 → 36 * #c6 ≤ L 6 4 0 + 10 * B4) := ⟨fun h' => absurd h' (by omega), fun h' => absurd h' (by omega)⟩
  if hn36 : #A = 36 then exact cU ok_cert_36 hn36 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  if hn37 : #A = 37 then exact cU ok_cert_37 hn37 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  if hn38 : #A = 38 then exact cU ok_cert_38 hn38 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  if hn39 : #A = 39 then exact cU ok_cert_39 hn39 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  if hn40 : #A = 40 then exact cU ok_cert_40 hn40 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  if hn41 : #A = 41 then exact cU ok_cert_41 hn41 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  if hn42 : #A = 42 then exact cU ok_cert_42 hn42 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  if hn43 : #A = 43 then exact cU ok_cert_43 hn43 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  if hn44 : #A = 44 then exact cU ok_cert_44 hn44 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  if hn45 : #A = 45 then exact cU ok_cert_45 hn45 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  if hn46 : #A = 46 then exact cU ok_cert_46 hn46 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  if hn47 : #A = 47 then exact cU ok_cert_47 hn47 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  if hn48 : #A = 48 then exact cU ok_cert_48 hn48 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  if hn49 : #A = 49 then exact cU ok_cert_49 hn49 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  if hn50 : #A = 50 then exact cU ok_cert_50 hn50 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  if hn51 : #A = 51 then exact cU ok_cert_51 hn51 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  if hn52 : #A = 52 then exact cU ok_cert_52 hn52 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  if hn53 : #A = 53 then exact cU ok_cert_53 hn53 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  if hn54 : #A = 54 then exact cU ok_cert_54 hn54 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  if hn55 : #A = 55 then exact cU ok_cert_55 hn55 (by decide) (by decide) rfl rfl (mG hA hinj (by omega) (by omega) hM hno4' 2 5 (Or.inr rfl) hd6' hE' hS95) else
  omega
