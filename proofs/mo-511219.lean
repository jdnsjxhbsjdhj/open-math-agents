-- Uses: #1616174, #1616177, #1622395, #1625205, #1625225, #1629861
import OMAStatements.S_mo_511219
namespace Mo511219
open OMA.S_mo_511219 Finset Real
open Nat (choose)
lemma aB {n:ℕ} {a b:Fin n×Fin n} (h:a=b):a.1.val=b.1.val:=congrArg (fun z=>z.1.val) h
lemma aC {n:ℕ} {a b:Fin n×Fin n} (h:a=b):a.2.val=b.2.val:=congrArg (fun z=>z.2.val) h
lemma an {α β:Type*} [DecidableEq β] {s:Finset α} {f:α->β} {b:β} (h:b∈s.image f):∃ a∈s,f a=b:=Finset.mem_image.mp h
lemma aL {α β:Type*} [DecidableEq β] {s:Finset α} {f:α->β} {b:β} (h:∃ a∈s,f a=b):b∈s.image f:=Finset.mem_image.mpr h
lemma bc {α β:Type*} [DecidableEq β] {s:Finset α} {f:α->β} {b:β}:b∈s.image f↔∃ a∈s,f a=b:=Finset.mem_image
lemma ar {α:Type*} {s:Finset α} {p:α->Prop} [DecidablePred p] {a:α} (h:a∈s.filter p):a∈s/\p a:=Finset.mem_filter.mp h
lemma bd {α:Type*} {s:Finset α} {p:α->Prop} [DecidablePred p] {a:α} (h:a∈s/\p a):a∈s.filter p:=Finset.mem_filter.mpr h
lemma bD {α:Type*} {s:Finset α} {p:α->Prop} [DecidablePred p] {a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
lemma cg {α:Type*} [DecidableEq α] {s t:Finset α} {a:α} (h:a∈s∪t):a∈s\/a∈t:=Finset.mem_union.mp h
lemma bi {α:Type*} [DecidableEq α] {s t:Finset α} {a:α}:a∈s∪t↔a∈s\/a∈t:=Finset.mem_union
lemma aQ {α:Type*} [DecidableEq α] {a b:α} {s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma cq {α:Type*} [DecidableEq α] {s t:Finset α} {a:α} (h:a∈s \ t):a∈s/\a∉t:=Finset.mem_sdiff.mp h
lemma dl {α:Type*} [DecidableEq α] {s t:Finset α} {a:α} (h:a∈s/\a∉t):a∈s \ t:=Finset.mem_sdiff.mpr h
lemma cr {α:Type*} [DecidableEq α] {a b:α} {s:Finset α}:a∈s.erase b↔a ≠ b/\a∈s:=Finset.mem_erase
lemma au {n:ℕ} {a b:Fin n}:a < b↔a.val < b.val:=Fin.lt_def
lemma bb {n:ℕ} {a b:Fin n}:a<=b↔a.val<=b.val:=Fin.le_def
lemma ad {n:ℕ} {a b:Fin n} (h:a.val=b.val):a=b:=Fin.ext h
lemma al {α β:Type*} {p q:α×β} (h1:p.1=q.1) (h2:p.2=q.2):p=q:=Prod.ext h1 h2
lemma ao {c:Prop} [Decidable c] {α:Sort*} (h:c) {t e:α}:(if c then t else e)=t:=if_pos h
lemma aj {c:Prop} [Decidable c] {α:Sort*} (h:¬c) {t e:α}:(if c then t else e)=e:=if_neg h
lemma af {α β:Sort*} {a b:α} (f:α->β) (h:a=b):f a=f b:=congrArg f h
lemma ab {a b:Prop} (h:a):a\/b:=Or.inl h
lemma ac {a b:Prop} (h:b):a\/b:=Or.inr h
lemma aW {a b:ℕ} (h:a < b):a % b=a:=Nat.mod_eq_of_lt h
lemma aw {α:Type*} [Preorder α] {a:α}:a<=a:=le_rfl
lemma bo {α:Type*} [DecidableEq α] {a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma ca {α:Type*} [DecidableEq α] {a b:α} {s:Finset α} (h:a∈s):a∈insert b s:=Finset.mem_insert_of_mem h
lemma cl {α:Type*} [DecidableEq α] (a:α) (s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma bJ {α:Type*} [DecidableEq α] {s:Finset α} (t:Finset α) {a:α} (h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bR {α:Type*} [DecidableEq α] (s:Finset α) {t:Finset α} {a:α} (h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bE {α:Type*} (a:α):a∉(∅:Finset α):=Finset.notMem_empty a
lemma bq {n m:ℕ}:m∈Finset.range n↔m < n:=Finset.mem_range
lemma bp {α:Type*} [Fintype α] (x:α):x∈(Finset.univ:Finset α):=Finset.mem_univ x
lemma ct {α:Type*} [DecidableEq α] (a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
lemma cM {α β:Type*} [DecidableEq β] (s:Finset α) {f:α->β} (hf:Function.Injective f):(s.image f).card=s.card:=Finset.card_image_of_injective s hf
lemma df {α:Type*} {l1 l2 l3:List α}:(l1++l2)++l3=l1++(l2++l3):=List.append_assoc l1 l2 l3
lemma bY {α:Type*} {a:α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma dc {α:Type*} {n:ℕ} {a:α}:List.replicate (n+1) a=a::List.replicate n a:=List.replicate_succ
abbrev cz {α β:Sort*} (f:α->β):=Function.Surjective f
lemma be {a b:Prop} (h:a) (hn:¬a):b:=absurd h hn
lemma cN {α:Type*} {p:α->Prop} {a b:Subtype p} (h:a.1=b.1):a=b:=Subtype.ext h
lemma dg {α:Type*} [DecidableEq α] {s t:Finset α}:Disjoint s t↔∀ ⦃a⦄,a∈s->a∉t:=Finset.disjoint_left
lemma dh {α:Type*} {s:Finset α}:s.card=0↔s=∅:=Finset.card_eq_zero
lemma cZ {α:Type*} {a b:α} [PartialOrder α] (h1:a<=b) (h2:b<=a):a=b:=le_antisymm h1 h2
lemma dm {V:Type*} {G:SimpleGraph V} {u v w:V} (h:G.Adj u v) (p:G.Walk v w):(SimpleGraph.Walk.cons h p).length=p.length+1:=SimpleGraph.Walk.length_cons h p
abbrev dB {V:Type*} {G:SimpleGraph V} {u v w:V} (h:G.Adj u v) (p:G.Walk v w):=SimpleGraph.Walk.cons h p
abbrev aK (n:ℕ):=Fin n×Fin n
lemma ch {α:Type*} {a b:α} {l1 l2:List α}:((a::l1)=(b::l2))=(a=b/\l1=l2):=List.cons.injEq a l1 b l2
lemma dO {α:Type*} {a:α} {l:List α}:a∈a::l:=List.mem_cons_self
lemma ex {a b:ℕ} (h:a<=b):∃ c,b=a+c:=Nat.exists_eq_add_of_le h
abbrev cu {α β:Type*} [Preorder α] [Preorder β] (f:α->β):=Monotone f
lemma dn {x y:ℝ} (hx:x ≠ 0) (hy:y ≠ 0):Real.log (x*y)=Real.log x+Real.log y:=Real.log_mul hx hy
lemma cR {n m:ℕ} (h:n=m) (i:Fin n):(Fin.cast h i).val=i.val:=Fin.val_cast h i
lemma dP {α:Type*} (l:List α):l++[]=l:=List.append_nil l
abbrev bf:=Finset
lemma cA {a b c:ℝ} (h:a<=b) (hc:0<=c):c*a<=c*b:=mul_le_mul_of_nonneg_left h hc
lemma dX {a b c:ℝ} (h:a<=b) (hc:0<=c):a*c<=b*c:=mul_le_mul_of_nonneg_right h hc
lemma dp {α:Type*} [DecidableEq α] {a b:α} {s:Finset α} (h:a∈s.erase b):a∈s:=Finset.mem_of_mem_erase h
lemma c4 (n:ℕ):(0:ℝ)<=(n:ℝ):=Nat.cast_nonneg n
lemma di (m n:ℕ):(m+n)%m=n%m:=Nat.add_mod_left m n
lemma dY {α:Type*} (l:List α):[]++l=l:=List.nil_append l
lemma i6 {V:Type*} {G:SimpleGraph V} {u v:V} (w:G.Walk u v) :∀k ≤ w.length,∃x,∃(i:G.Walk u x) (e:G.Walk x v),i.length=k/\e.length=w.length-k:=by
 induction w with
 | nil=>
  intro k hk;have A:k=0:=by simpa using hk
  subst A;exact⟨_,.nil,.nil,rfl,rfl⟩
 | @cons a b c h w B=>
  intro k hk;cases k with
  | zero=>exact⟨a,.nil,.cons h w,rfl,by simp⟩
  | succ k=>have hk':k<=w.length:=(by simpa using hk);obtain⟨x,i,e,h1,h2⟩:=B k hk';exact⟨x,.cons h i,e,by simp[h1],by simp[h2]⟩
lemma i7 {n:ℕ} {R:Tri n} {k c:ℕ} (hk:k<=c) (hc:0 < s n R c) :0 < s n R k:=by
 have H:({U:Tri n | (assoc n).Reachable R U/\(assoc n).dist R U=c}).Nonempty:=Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hc);obtain⟨U,A,C⟩:=H;obtain⟨w,hw⟩:=A.exists_walk_length_eq_dist;obtain⟨V,N,K,G,a5⟩:=i6 w k (by omega);have e:(assoc n).Reachable R V:=⟨N⟩;have Y:(assoc n).dist R V<=k:=G▸(assoc n).dist_le N;have a4:(assoc n).dist V U<=c-k:=by
  have:=(assoc n).dist_le K
  omega
 have T:c<=(assoc n).dist R V+(assoc n).dist V U:=by obtain⟨p1,L⟩:=e.exists_walk_length_eq_dist;have i:(assoc n).Reachable V U:=⟨K⟩;obtain⟨Z,Q⟩:=i.exists_walk_length_eq_dist;have D:=(assoc n).dist_le (p1.append Z);rw[SimpleGraph.Walk.length_append,L,Q,C] at D;exact D
 have B:(assoc n).dist R V=k:=by omega
 have:Finite (Tri n):=by unfold Tri;infer_instance
 have E:({X:Tri n | (assoc n).Reachable R X/\(assoc n).dist R X=k}).Finite:=Set.toFinite _;exact (Set.ncard_pos E).mpr ⟨V,e,B⟩
noncomputable def W (n M:ℕ) (R:Tri n) (z0:ℝ) (h:ℕ):ℝ:=(s n R (M+1+h):ℝ)*z0^h/(4:ℝ)^M
lemma i8 {L:ℕ->ℝ} {a c:ℕ} (e:∀k,a<=k->k+2<=c->L (k+2)-L (k+1)<=L (k+1)-L k) :∀{i j:ℕ},a<=i->i<=j->j+1<=c->L (j+1)-L j<=L (i+1)-L i:=by
 intro i j hi B C;induction j with
 | zero=>
  have:i=0:=by omega
  subst this;exact aw
 | succ j A=>
  by_cases h:i<=j
  . exact (e j (by omega) (by omega)).trans (A h (by omega))
  . have:i=j+1:=by omega
    subst this;exact aw
lemma i9 {L:ℕ->ℝ} {a b c:ℕ} (e:∀{i j:ℕ},a<=i->i<=j->j+1<=c->L (j+1)-L j<=L (i+1)-L i) (H:a<=b) (N:b<=c) (K:1<=b) :∀k,a<=k->k<=b->((b-k:ℕ):ℝ)*(L b-L (b-1))<=L b-L k:=by
 intro k B C;obtain⟨d,Q⟩:=ex C;induction d generalizing k with
 | zero=>
  have:k=b:=by omega
  subst this;simp
 | succ d G=>
  have E:=G (k+1) (by omega) (by omega) (by omega);have D:L b-L (b-1)<=L (k+1)-L k:=by
   have:=e B (by omega:k<=b-1) (by omega:(b-1)+1<=c)
   rwa[show b-1+1=b by omega] at this
  have A:b-k=(b-(k+1))+1:=by omega
  rw[A,Nat.cast_add,Nat.cast_one];linarith
lemma ja {L:ℕ->ℝ} {a b c:ℕ} (e:∀{i j:ℕ},a<=i->i<=j->j+1<=c->L (j+1)-L j<=L (i+1)-L i) (B:a<=b) (K:b<=c) :∀k,b<=k->k<=c->L k-L b<=((k-b:ℕ):ℝ)*(L (b+1)-L b):=by
 intro k C H;obtain⟨d,N⟩:=ex C;induction d generalizing k with
 | zero=>
  have:k=b:=by omega
  subst this;simp
 | succ d G=>
  have D:=G (k-1) (by omega) (by omega) (by omega);have E:L k-L (k-1)<=L (b+1)-L b:=by
   have:=e B (by omega:b<=k-1) (by omega:(k-1)+1<=c)
   rwa[show k-1+1=k by omega] at this
  have A:k-b=(k-1-b)+1:=by omega
  rw[A,Nat.cast_add,Nat.cast_one];linarith
lemma jb {n M:ℕ} (hn:3<=n) (R:Tri n) {z0:ℝ} (b7:0 < z0) {a b c:ℕ} (b5:a < b) (c2:b < c) {B:ℝ} (ha:exp B < W n M R z0 a) (hc:exp B < W n M R z0 c) (hb:W n M R z0 b<=exp B) :¬(type_of%@OMA.S_mo_511219.main):=by
 intro N;have a7:(0:ℝ) < (4:ℝ)^M:=by positivity
 have E:0 < s n R (M+1+c):=by
  by_contra h0;have hs0:s n R (M+1+c)=0:=by omega
  have bz:W n M R z0 c=0:=by simp[W,hs0]
  have:0 < exp B:=exp_pos B;linarith
 have e:∀k,k<=c->0 < W n M R z0 k:=by intro k hk;have a5:0 < s n R (M+1+k):=i7 (by omega) E;have bs:(0:ℝ) < (s n R (M+1+k):ℝ):=Nat.cast_pos.mpr a5;unfold W;positivity
 let L:ℕ->ℝ:=fun k=>log (W n M R z0 k);have T:∀k,a<=k->k+2<=c->L (k+2)-L (k+1)<=L (k+1)-L k:=by
  intro k _ c1;have a4:=N n hn R (M+1+(k+1)) (by omega);have V:s n R (M+1+k)*s n R (M+1+(k+2))<=s n R (M+1+(k+1))^2:=by have h1:M+1+(k+1)-1=M+1+k:=(by omega);have h2:M+1+(k+1)+1=M+1+(k+2):=(by omega);rwa[h1,h2] at a4
  have U:(s n R (M+1+k):ℝ)*(s n R (M+1+(k+2)):ℝ)<=(s n R (M+1+(k+1)):ℝ)^2:=by exact_mod_cast V
  have Y:W n M R z0 k*W n M R z0 (k+2)<=W n M R z0 (k+1)^2:=by unfold W;have Q:z0^k*z0^(k+2)=(z0^(k+1))^2:=(by ring);have Z:((s n R (M+1+k):ℝ)*z0^k/(4:ℝ)^M)*((s n R (M+1+(k+2)):ℝ)*z0^(k+2)/(4:ℝ)^M)=((s n R (M+1+k):ℝ)*(s n R (M+1+(k+2)):ℝ))*((z0^(k+1))^2/((4:ℝ)^M)^2):=(by rw[←Q];ring);have X:((s n R (M+1+(k+1)):ℝ)*z0^(k+1)/(4:ℝ)^M)^2=(s n R (M+1+(k+1)):ℝ)^2*((z0^(k+1))^2/((4:ℝ)^M)^2):=(by ring);rw[Z,X];exact dX U (by positivity)
  have C:=e k (by omega);have b0:=e (k+1) (by omega);have D:=e (k+2) (by omega);have K:=log_le_log (mul_pos C D) Y;rw[dn C.ne' D.ne',log_pow] at K;dsimp[L];push_cast at K;linarith
 have A:∀{i j:ℕ},a<=i->i<=j->j+1<=c->L (j+1)-L j<=L (i+1)-L i:=i8 T;have h1:=i9 (b:=b) A (by omega) (by omega) (by omega) a aw (by omega);have h2:=ja (b:=b) A (by omega) (by omega) c (by omega) aw;have b3:L (b+1)-L b<=L b-L (b-1):=by
  have:=A (by omega:a<=b-1) (by omega:b-1<=b) (by omega:b+1<=c)
  rwa[show b-1+1=b by omega] at this
 have G:(0:ℝ) < ((c-b:ℕ):ℝ):=Nat.cast_pos.mpr (by omega);have H:(0:ℝ) < ((b-a:ℕ):ℝ):=Nat.cast_pos.mpr (by omega);have hL1:((c-b:ℕ):ℝ)*((b-a:ℕ):ℝ)*(L b-L (b-1))<=((c-b:ℕ):ℝ)*(L b-L a):=by nlinarith
 have hL2:((b-a:ℕ):ℝ)*(L c-L b)<=((b-a:ℕ):ℝ)*((c-b:ℕ):ℝ)*(L (b+1)-L b):=by nlinarith
 have b4:((b-a:ℕ):ℝ)*(L c-L b)<=((c-b:ℕ):ℝ)*(L b-L a):=by have a6:(0:ℝ) < ((b-a:ℕ):ℝ)*((c-b:ℕ):ℝ):=mul_pos H G;nlinarith
 have c0:B < L a:=by dsimp[L];rw[←log_exp B];exact log_lt_log (exp_pos B) ha
 have c3:B < L c:=by dsimp[L];rw[←log_exp B];exact log_lt_log (exp_pos B) hc
 have b6:L b<=B:=by dsimp[L];rw[←log_exp B];exact log_le_log (e b (by omega)) hb
 nlinarith
def cd (q:ℚ):ℕ->ℚ
 | 0=>0
 | n+1=>cd q n+q^(2*n+1)/(2*n+1:ℚ)
lemma gH (q:ℚ) (N:ℕ) :cd q N=∑j∈range N,q^(2*j+1)/(2*j+1:ℚ):=by
 induction N with
 | zero=>simp[cd]
 | succ n e=>rw[sum_range_succ,←e];rfl
def bx (q:ℚ) (N:ℕ):ℚ:=2*cd q N
def cD (q:ℚ) (N:ℕ):ℚ:=bx q N+2*q^(2*N+1)/((2*N+1:ℚ)*(1-q^2))
lemma gI (x:ℝ) (N:ℕ) (e:1-x^2≠0) :∑j∈range N,x^(2*j)=(1-x^(2*N))/(1-x^2):=by
 have h1:∀j,x^(2*j)=(x^2)^j:=fun j=>by rw[pow_mul]
 simp_rw [h1];rw[geom_sum_eq (by intro h;apply e;linarith)];have i:(x^2)^N=x^(2*N):=by rw[←pow_mul]
 rw[i];field_simp[e,show x^2-1≠0 by intro h;apply e;linarith]
 ring
lemma ey {x:ℝ} (h1:-1 < x) (h2:x < 1) :HasDerivAt (fun t:ℝ=>log ((1+t)/(1-t))) (2/(1-x^2)) x:=by
 have i:0 < 1+x:=by linarith
 have e:0 < 1-x:=by linarith
 have B:∀ᶠ t in nhds x,log ((1+t)/(1-t))=log (1+t)-log (1-t):=by have A:IsOpen {t:ℝ | 0 < 1+t/\0 < 1-t}:=(isOpen_lt continuous_const (continuous_const.add continuous_id)).inter (isOpen_lt continuous_const (continuous_const.sub continuous_id));filter_upwards [A.mem_nhds ⟨i,e⟩] with t ⟨ht1,ht2⟩;exact log_div ht1.ne' ht2.ne'
 have hd1:HasDerivAt (fun t:ℝ=>log (1+t)) (1/(1+x)) x:=by
  have:=((hasDerivAt_id x).const_add 1).log i.ne'
  simpa[one_div] using this
 have G:HasDerivAt (fun t:ℝ=>log (1-t)) (-1/(1-x)) x:=by
  have h0:HasDerivAt (fun t:ℝ=>1-t) (-1) x:=by simpa using (hasDerivAt_id x).const_sub (1:ℝ)
  have:=h0.log e.ne'
  simpa[neg_div] using this
 have E:=hd1.fun_sub G;have C:(1:ℝ)-x^2≠0:=by nlinarith
 have D:1/(1+x) - -1/(1-x)=2/(1-x^2):=by field_simp[i.ne',e.ne',C];ring
 rw[D] at E;exact E.congr_of_eventuallyEq B
lemma ez (N:ℕ) (x:ℝ) :HasDerivAt (fun t:ℝ=>2*∑j∈range N,t^(2*j+1)/(2*j+1:ℝ)) (2*∑j∈range N,x^(2*j)) x:=by
 have i:HasDerivAt (fun t:ℝ=>∑j∈range N,t^(2*j+1)/(2*j+1:ℝ)) (∑j∈range N,x^(2*j)) x:=by
  have e:∀j∈range N,HasDerivAt (fun t:ℝ=>t^(2*j+1)/(2*j+1:ℝ)) (x^(2*j)) x:=by intro j _;have h1:=(hasDerivAt_pow (2*j+1) x).div_const (2*j+1:ℝ);have A:(2*j+1:ℝ)≠0:=(by positivity);have B:(↑(2*j+1)*x^(2*j+1-1))/(2*(j:ℝ)+1)=x^(2*j):=(by simp only[Nat.add_sub_cancel];push_cast;field_simp[A]);rwa[B] at h1
  exact HasDerivAt.fun_sum e
 exact i.const_mul 2
lemma fR (u:ℚ) (N:ℕ) (hu:1<=u) :(bx ((u-1)/(u+1)) N:ℝ)<=log (u:ℝ):=by
 set q:ℝ:=((u:ℝ)-1)/((u:ℝ)+1);have U:(1:ℝ)<=(u:ℝ):=by exact_mod_cast hu
 have A:0<=q:=by dsimp[q];positivity
 have i:q < 1:=by dsimp[q];rw[div_lt_one (by linarith)];linarith
 have D:(1+q)/(1-q)=(u:ℝ):=by
  dsimp[q];have K:(u:ℝ)+1≠0:=by linarith
  field_simp[K];ring
 let f:ℝ->ℝ:=fun t=>
  log ((1+t)/(1-t))-2*∑j∈range N,t^(2*j+1)/(2*j+1:ℝ)
 have H:MonotoneOn f (Set.Icc 0 q):=by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 q)
  . intro t e;have ht1:-1 < t:=(by linarith[e.1]);have ht2:t < 1:=(by linarith[e.2,i]);exact ((ey ht1 ht2).fun_sub (ez N t)).continuousAt.continuousWithinAt
  . intro t e;rw[interior_Icc] at e;have ht1:-1 < t:=(by linarith[e.1]);have ht2:t < 1:=(by linarith[e.2,i]);exact ((ey ht1 ht2).fun_sub (ez N t)).differentiableAt.differentiableWithinAt
  . intro t e;rw[interior_Icc] at e;have ht1:-1 < t:=(by linarith[e.1]);have ht2:t < 1:=(by linarith[e.2,i]);have Q:=(ey ht1 ht2).fun_sub (ez N t);rw[Q.deriv];have B:0 < 1-t^2:=(by nlinarith[e.1,ht2]);rw[gI t N B.ne'];have E:2/(1-t^2)-2*((1-t^(2*N))/(1-t^2))=2*t^(2*N)/(1-t^2):=(by field_simp[B.ne'];ring);rw[E];have T:0<=t:=e.1.le;positivity
 have C:f 0<=f q:=H ⟨aw,A⟩ ⟨A,aw⟩ A;have L:f 0=0:=by simp[f]
 have G:(bx ((u-1)/(u+1)) N:ℝ)=2*∑j∈range N,q^(2*j+1)/(2*j+1:ℝ):=by rw[bx,gH];push_cast;rfl
 rw[L] at C;dsimp[f] at C;rw[D,←G] at C;linarith
lemma fS (u:ℚ) (N:ℕ) (hu:1<=u) :log (u:ℝ)<=(cD ((u-1)/(u+1)) N:ℝ):=by
 set q:ℝ:=((u:ℝ)-1)/((u:ℝ)+1);have a5:(1:ℝ)<=(u:ℝ):=by exact_mod_cast hu
 have C:0<=q:=by dsimp[q];positivity
 have B:q < 1:=by dsimp[q];rw[div_lt_one (by linarith)];linarith
 have A:0 < 1-q^2:=by nlinarith
 have H:(1+q)/(1-q)=(u:ℝ):=by
  dsimp[q];have E:(u:ℝ)+1≠0:=by linarith
  field_simp[E];ring
 let f:ℝ->ℝ:=fun t=>
  2*∑j∈range N,t^(2*j+1)/(2*j+1:ℝ)+2*t^(2*N+1)/((2*N+1:ℝ)*(1-q^2)) - log ((1+t)/(1-t))
 have e:∀t:ℝ,HasDerivAt (fun s:ℝ=>2*s^(2*N+1)/((2*N+1:ℝ)*(1-q^2))) (2*t^(2*N)/(1-q^2)) t:=by
  intro t;have h1:=((hasDerivAt_pow (2*N+1) t).const_mul 2).div_const ((2*N+1:ℝ)*(1-q^2));have E:(2*N+1:ℝ)≠0:=by positivity
  have Y:(2*(↑(2*N+1)*t^(2*N+1-1)))/((2*(N:ℝ)+1)*(1-q^2))=2*t^(2*N)/(1-q^2):=by simp only[Nat.add_sub_cancel];push_cast;field_simp[E,A.ne']
  rwa[Y] at h1
 have T:MonotoneOn f (Set.Icc 0 q):=by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 q)
  . intro t i;have ht1:-1 < t:=(by linarith[i.1]);have ht2:t < 1:=(by linarith[i.2,B]);exact (((ez N t).fun_add (e t)).fun_sub (ey ht1 ht2)).continuousAt.continuousWithinAt
  . intro t i;rw[interior_Icc] at i;have ht1:-1 < t:=(by linarith[i.1]);have ht2:t < 1:=(by linarith[i.2,B]);exact (((ez N t).fun_add (e t)).fun_sub (ey ht1 ht2)).differentiableAt.differentiableWithinAt
  . intro t i;rw[interior_Icc] at i;have ht1:-1 < t:=(by linarith[i.1]);have ht2:t < 1:=(by linarith[i.2,B]);have Z:=((ez N t).fun_add (e t)).fun_sub (ey ht1 ht2);rw[Z.deriv];have D:0 < 1-t^2:=(by nlinarith[i.1,ht2]);rw[gI t N D.ne'];have K:2*((1-t^(2*N))/(1-t^2))+2*t^(2*N)/(1-q^2) - 2/(1-t^2)=2*t^(2*N)*(1/(1-q^2)-1/(1-t^2)):=(by field_simp[D.ne',A.ne'];ring);rw[K];have V:1-q^2<=1-t^2:=(by nlinarith[i.1,i.2]);have U:1/(1-t^2)<=1/(1-q^2):=one_div_le_one_div_of_le A V;have a4:0<=t:=i.1.le;have L:0<=2*t^(2*N):=(by positivity);exact mul_nonneg L (sub_nonneg.mpr U)
 have G:f 0<=f q:=T ⟨aw,C⟩ ⟨C,aw⟩ C;have X:f 0=0:=by simp[f]
 have Q:(cD ((u-1)/(u+1)) N:ℝ)=2*∑j∈range N,q^(2*j+1)/(2*j+1:ℝ)+2*q^(2*N+1)/((2*N+1:ℝ)*(1-q^2)):=by rw[cD,bx,gH];push_cast;rfl
 rw[X] at G;dsimp[f] at G;rw[H,←Q] at G;linarith
lemma eQ (n u:ℕ) {p q:ℝ} (hp:0 < p) (hq:0 < q) (a5:p+q=1) (hu:u<=n) (a7:(u:ℝ)<=(n+1:ℝ)*p) (b0:(n+1:ℝ)*p<=(u+1:ℝ)) :(1:ℝ)/(n+1:ℝ)<=(choose n u:ℝ)*p^u*q^(n-u):=by
 let T:ℕ->ℝ:=fun k=>(choose n k:ℝ)*p^k*q^(n-k);have C:∀k < n,((k+1:ℕ):ℝ)*q*T (k+1)=((n-k:ℕ):ℝ)*p*T k:=by
  intro k hk;dsimp[T];have hch:(k+1)*choose n (k+1)=(n-k)*choose n k:=by
   have:=Nat.choose_succ_right_eq n k
   linarith
  have Y:((k+1:ℕ):ℝ)*(choose n (k+1):ℝ)=((n-k:ℕ):ℝ)*(choose n k:ℝ):=by exact_mod_cast hch
  have Z:n-k=(n-(k+1))+1:=by omega
  have L:q^(n-k)=q^(n-(k+1))*q:=by rw[Z,pow_succ]
  rw[L,pow_succ p k]
  calc ((k+1:ℕ):ℝ)*q*((choose n (k+1):ℝ)*(p^k*p)*q^(n-(k+1)))
    =(((k+1:ℕ):ℝ)*(choose n (k+1):ℝ))*(p^k*p*(q^(n-(k+1))*q)):=by ring
    _=(((n-k:ℕ):ℝ)*(choose n k:ℝ))*(p^k*p*(q^(n-(k+1))*q)):=by rw[Y]
    _=((n-k:ℕ):ℝ)*p*((choose n k:ℝ)*p^k*(q^(n-(k+1))*q)):=by ring
 have U:∀k < u,T k<=T (k+1):=by
  intro k hk;have i:k < n:=by omega
  have hs:=C k i;have a4:((k+1:ℕ):ℝ)*q<=((n-k:ℕ):ℝ)*p:=by have H:((k+1:ℕ):ℝ)<=(u:ℝ):=(by exact_mod_cast hk);have E:((n-k:ℕ):ℝ)=(n:ℝ)-(k:ℝ):=Nat.cast_sub (by omega);rw[E];push_cast at H ⊢;nlinarith
  have a6:0<=T k:=by dsimp[T];positivity
  have X:0 < ((k+1:ℕ):ℝ)*q:=by positivity
  nlinarith
 have N:∀k,u<=k->k < n->T (k+1)<=T k:=by
  intro k G i;have hs:=C k i;have a4:((n-k:ℕ):ℝ)*p<=((k+1:ℕ):ℝ)*q:=by have H:(u+1:ℝ)<=((k+1:ℕ):ℝ):=(by exact_mod_cast Nat.succ_le_succ G);have E:((n-k:ℕ):ℝ)=(n:ℝ)-(k:ℝ):=Nat.cast_sub (by omega);rw[E];push_cast at H ⊢;nlinarith
  have a6:0<=T k:=by dsimp[T];positivity
  have X:0 < ((k+1:ℕ):ℝ)*q:=by positivity
  nlinarith
 have B:∀k ≤ u,T k<=T u:=by
  intro k hk;obtain⟨d,hd⟩:=ex hk;induction d generalizing k with
  | zero=>have:k=u:=(by omega);subst this;exact aw
  | succ d Q=>have h1:T k<=T (k+1):=U k (by omega);have h2:=Q (k+1) (by omega) (by omega);linarith
 have A:∀k,u<=k->k<=n->T k<=T u:=by
  intro k G i;obtain⟨d,hd⟩:=ex G;induction d generalizing k with
  | zero=>have:k=u:=(by omega);subst this;exact aw
  | succ d Q=>
   have h1:T k<=T (k-1):=by
    have:=N (k-1) (by omega) (by omega)
    rwa[show k-1+1=k by omega] at this
   have h2:=Q (k-1) (by omega) (by omega) (by omega);linarith
 have V:∀k∈range (n+1),T k<=T u:=by
  intro k hk;have i:k<=n:=Nat.lt_succ_iff.mp (bq.mp hk);by_cases h:k<=u
  . exact B k h
  . exact A k (by omega) i
 have D:∑k∈range (n+1),T k=1:=by have K:=add_pow p q n;rw[a5,one_pow] at K;rw[K];apply sum_congr rfl;intro k _;dsimp[T];ring
 have e:∑k∈range (n+1),T k<=((n+1:ℕ):ℝ)*T u:=by
  calc ∑k∈range (n+1),T k
    <=∑_k∈range (n+1),T u:=sum_le_sum V
    _=((n+1:ℕ):ℝ)*T u:=by simp
 rw[D] at e;rw[div_le_iff₀ (by positivity)];push_cast at e;linarith
lemma jc (n:ℕ) :(4:ℝ)^n/(((n+1:ℕ):ℝ)*((2*n+1:ℕ):ℝ))<=(choose (2*n) n:ℝ)/((n+1:ℕ):ℝ):=by
 have A:=eQ (2*n) n (p:=1/2) (q:=1/2) (by norm_num) (by norm_num) (by norm_num) (by omega) (by push_cast;linarith) (by push_cast;linarith);have B:2*n-n=n:=by omega
 rw[B] at A;have C:((1/2:ℝ)^n)*((1/2:ℝ)^n)=((4:ℝ)^n)⁻¹:=by rw[←mul_pow,show (1/2:ℝ)*(1/2)=(4:ℝ)⁻¹ by norm_num,inv_pow]
 have e:(0:ℝ) < (4:ℝ)^n:=by positivity
 have D:(4:ℝ)^n/((2*n+1:ℕ):ℝ)<=(choose (2*n) n:ℝ):=by
  have hm':(1:ℝ)/((2*n+1:ℕ):ℝ)<=(choose (2*n) n:ℝ)*((4:ℝ)^n)⁻¹:=by have:(choose (2*n) n:ℝ)*(1/2)^n*(1/2)^n=(choose (2*n) n:ℝ)*((1/2)^n*(1/2)^n):=(by ring);rw[this,C] at A;push_cast at A ⊢;exact A
  rw[div_le_iff₀ (by positivity)]
  have:=cA hm' e.le
  rw[mul_div_assoc',mul_one] at this;have i:(4:ℝ)^n*((choose (2*n) n:ℝ)*((4:ℝ)^n)⁻¹)=(choose (2*n) n:ℝ):=by field_simp[e.ne']
  rw[i] at this;rw[div_le_iff₀ (by positivity)] at this;linarith
 have E:(0:ℝ) < ((n+1:ℕ):ℝ):=by positivity
 calc (4:ℝ)^n/(((n+1:ℕ):ℝ)*((2*n+1:ℕ):ℝ))
   =((4:ℝ)^n/((2*n+1:ℕ):ℝ))/((n+1:ℕ):ℝ):=by ring
   _<=(choose (2*n) n:ℝ)/((n+1:ℕ):ℝ):=div_le_div_of_nonneg_right D E.le
lemma jd (k g:ℕ) {a:ℝ} (B:0 < a) (N:a < 1) (hk:1<=k) (Q:k<=g) (K:((g-k:ℕ):ℝ)<=((2*g-k:ℕ)+1:ℝ)*a) (L:((2*g-k:ℕ)+1:ℝ)*a<=((g-k:ℕ)+1:ℝ)) :(k:ℝ)/(((2*g-k:ℕ):ℝ)*((2*g-k+1:ℕ):ℝ))*(a^k/(a*(1-a))^g)<=(k:ℝ)/((2*g-k:ℕ):ℝ)*(choose (2*g-k) (g-k):ℝ):=by
 have A:=eQ (2*g-k) (g-k) (p:=a) (q:=1-a) B (by linarith) (by ring) (by omega) K L;have E:2*g-k-(g-k)=g:=by omega
 rw[E] at A;have G:a^(g-k)*(1-a)^g=(a*(1-a))^g/a^k:=by
  rw[mul_pow];have e:a^g=a^(g-k)*a^k:=by rw[←pow_add,show g-k+k=g by omega]
  rw[e];field_simp[B.ne']
 have i:0 < (a*(1-a))^g/a^k:=by
  have:0 < 1-a:=by linarith
  positivity
 have hch:(1:ℝ)/((2*g-k+1:ℕ):ℝ)*(a^k/(a*(1-a))^g)<=(choose (2*g-k) (g-k):ℝ):=by
  have hm':(1:ℝ)/((2*g-k+1:ℕ):ℝ)<=(choose (2*g-k) (g-k):ℝ)*((a*(1-a))^g/a^k):=by have:(choose (2*g-k) (g-k):ℝ)*a^(g-k)*(1-a)^g=(choose (2*g-k) (g-k):ℝ)*(a^(g-k)*(1-a)^g):=(by ring);rw[this,G] at A;push_cast at A ⊢;exact A
  have C:a^k/(a*(1-a))^g=((a*(1-a))^g/a^k)⁻¹:=by rw[inv_div]
  rw[C];have H:=dX hm' (inv_nonneg.mpr i.le);rwa[mul_assoc,mul_inv_cancel₀ i.ne',mul_one] at H
 have D:0<=(k:ℝ)/((2*g-k:ℕ):ℝ):=by positivity
 calc (k:ℝ)/(((2*g-k:ℕ):ℝ)*((2*g-k+1:ℕ):ℝ))*
   (a^k/(a*(1-a))^g)
   =((k:ℝ)/((2*g-k:ℕ):ℝ))*((1:ℝ)/((2*g-k+1:ℕ):ℝ)*(a^k/(a*(1-a))^g)):=by ring
   _<=((k:ℝ)/((2*g-k:ℕ):ℝ))*(choose (2*g-k) (g-k):ℝ):=cA hch D
lemma je (n u v e i:ℕ) {a b:ℝ} (b0:0 < a) (d0:a < 1) (b3:0 < b) (cs:b < 1) (c3:u+v=n) (hu1:1<=u) (d3:1<=v) (d1:u<=e) (d2:v<=i) (Y:(u:ℝ)<=(n+1:ℝ)*((1-a)⁻¹/((1-a)⁻¹+(1-b)⁻¹))) (U:(n+1:ℝ)*((1-a)⁻¹/((1-a)⁻¹+(1-b)⁻¹))<=(u+1:ℝ)) (b6:((u-1:ℕ):ℝ)<=(e:ℝ)*(1-a)) (c1:(e:ℝ)*(1-a)<=((u-1:ℕ)+1:ℝ)) (bs:((v-1:ℕ):ℝ)<=(i:ℝ)*(1-b)) (c0:(i:ℝ)*(1-b)<=((v-1:ℕ)+1:ℝ)) :(1:ℝ)/((n+1:ℕ):ℝ)*((1-a)/(e:ℝ))*((1-b)/(i:ℝ))*((a*b*((1-a)⁻¹+(1-b)⁻¹))^n/(a^(e+v)*b^(u+i)))<=(choose n u:ℝ)*(choose (e-1) (u-1):ℝ)*(choose (i-1) (v-1):ℝ):=by
 have a7:0 < 1-a:=by linarith
 have a6:0 < 1-b:=by linarith
 have hS:0 < (1-a)⁻¹+(1-b)⁻¹:=by positivity
 set p:=(1-a)⁻¹/((1-a)⁻¹+(1-b)⁻¹);set q:=(1-b)⁻¹/((1-a)⁻¹+(1-b)⁻¹);have b7:p+q=1:=by dsimp[p,q];field_simp[hS.ne']
 have hm1:=eQ n u (p:=p) (q:=q) (by positivity) (by positivity) b7 (by omega) Y U;have C:((e-1:ℕ):ℝ)+1=(e:ℝ):=by rw[Nat.cast_sub (by omega:1<=e)];norm_num
 have D:((i-1:ℕ):ℝ)+1=(i:ℝ):=by rw[Nat.cast_sub (by omega:1<=i)];norm_num
 have hm2:=eQ (e-1) (u-1) (p:=1-a) (q:=a) a7 b0 (by ring) (by omega) (by rwa[C]) (by rwa[C]);have hm3:=eQ (i-1) (v-1) (p:=1-b) (q:=b) a6 b3 (by ring) (by omega) (by rwa[D]) (by rwa[D]);have Z:n-u=v:=by omega
 have X:e-1-(u-1)=e-u:=by omega
 have V:i-1-(v-1)=i-v:=by omega
 rw[Z] at hm1;rw[X,C] at hm2;rw[V,D] at hm3;have b5:=mul_le_mul hm1 hm2 (by positivity) (by positivity);have G:=mul_le_mul b5 hm3 (by positivity) (by positivity);have L :p^u*q^v*((1-a)^(u-1)*a^(e-u))*((1-b)^(v-1)*b^(i-v))=(a^(e+v)*b^(u+i)) /((1-a)*(1-b)*(a*b*((1-a)⁻¹+(1-b)⁻¹))^n):=by
  have bz:p^u=((1-a)^u)⁻¹/((1-a)⁻¹+(1-b)⁻¹)^u:=by dsimp[p];rw[div_pow,inv_pow]
  have c2:q^v=((1-b)^v)⁻¹/((1-a)⁻¹+(1-b)⁻¹)^v:=by dsimp[q];rw[div_pow,inv_pow]
  have b4:(a*b*((1-a)⁻¹+(1-b)⁻¹))^n=(a^u*a^v)*(b^u*b^v)*(((1-a)⁻¹+(1-b)⁻¹)^u*((1-a)⁻¹+(1-b)⁻¹)^v):=by rw[←c3,mul_pow,mul_pow,pow_add,pow_add,pow_add]
  rw[bz,c2,b4];have a5:a^(e+v)=a^(e-u)*a^u*a^v:=by rw[←pow_add,←pow_add];congr 1;omega
  have a4:b^(u+i)=b^(i-v)*b^u*b^v:=by rw[←pow_add,←pow_add];congr 1;omega
  have Q:(1-a)^u=(1-a)^(u-1)*(1-a):=by conv_lhs=>rw[show u=(u-1)+1 by omega,pow_succ]
  have T:(1-b)^v=(1-b)^(v-1)*(1-b):=by conv_lhs=>rw[show v=(v-1)+1 by omega,pow_succ]
  rw[a5,a4,Q,T];field_simp[b0.ne',b3.ne',a7.ne',a6.ne',hS.ne']
 have N :(choose n u:ℝ)*p^u*q^v*((choose (e-1) (u-1):ℝ)*(1-a)^(u-1)*a^(e-u))*((choose (i-1) (v-1):ℝ)*(1-b)^(v-1)*b^(i-v))=((choose n u:ℝ)*(choose (e-1) (u-1):ℝ)*(choose (i-1) (v-1):ℝ))*(a^(e+v)*b^(u+i)) /((1-a)*(1-b)*(a*b*((1-a)⁻¹+(1-b)⁻¹))^n):=by rw[mul_div_assoc,←L];ring
 rw[N] at G;have B:0 < (1-a)*(1-b)*(a*b*((1-a)⁻¹+(1-b)⁻¹))^n:=by positivity
 have A:0 < a^(e+v)*b^(u+i):=by positivity
 have E:=dX G (div_nonneg B.le A.le);have H :((choose n u:ℝ)*(choose (e-1) (u-1):ℝ)*(choose (i-1) (v-1):ℝ))*(a^(e+v)*b^(u+i)) /((1-a)*(1-b)*(a*b*((1-a)⁻¹+(1-b)⁻¹))^n)*(((1-a)*(1-b)*(a*b*((1-a)⁻¹+(1-b)⁻¹))^n) /(a^(e+v)*b^(u+i)))=(choose n u:ℝ)*(choose (e-1) (u-1):ℝ)*(choose (i-1) (v-1):ℝ):=by field_simp[B.ne',A.ne']
 rw[H] at E;have K :(1:ℝ)/((n+1:ℕ):ℝ)*((1-a)/(e:ℝ))*((1-b)/(i:ℝ))*((a*b*((1-a)⁻¹+(1-b)⁻¹))^n/(a^(e+v)*b^(u+i)))=(1:ℝ)/((n:ℝ)+1)*(1/(e:ℝ))*(1/(i:ℝ))*(((1-a)*(1-b)*(a*b*((1-a)⁻¹+(1-b)⁻¹))^n) /(a^(e+v)*b^(u+i))):=by push_cast;ring
 rw[K];exact E
lemma jf:(6931471805589/10000000000000:ℝ)<=log 2:=by
 have h1:=fR 2 11 (by norm_num);have h2:(6931471805589/10000000000000:ℚ)<=bx ((2-1)/(2+1)) 11:=by norm_num[bx,cd]
 have e:((6931471805589/10000000000000:ℚ):ℝ)<=(bx ((2-1)/(2+1)) 11:ℝ):=by exact_mod_cast h2
 push_cast at e;linarith
lemma fi:log 2<=(8664339757/12500000000:ℝ):=by
 have h1:=fS 2 11 (by norm_num);have h2:cD ((2-1)/(2+1)) 11<=(8664339757/12500000000:ℚ):=by norm_num[cD,bx,cd]
 have e:(cD ((2-1)/(2+1)) 11:ℝ)<=((8664339757/12500000000:ℚ):ℝ):=by exact_mod_cast h2
 push_cast at e;linarith
lemma ee (r v:ℚ) (k:ℕ) (c:ℚ) (N:ℕ) (A:1<=v) (hr:v/(2:ℚ)^k<=r) (D:c<=bx ((v-1)/(v+1)) N) :(c:ℝ)-(k:ℝ)*(8664339757/12500000000:ℝ)<=log (r:ℝ):=by
 have i:(0:ℝ) < (v:ℝ):=by exact_mod_cast (lt_of_lt_of_le zero_lt_one A)
 have e:(0:ℝ) < (2:ℝ)^k:=by positivity
 have C:(v:ℝ)/(2:ℝ)^k<=(r:ℝ):=by exact_mod_cast hr
 have B:log ((v:ℝ)/(2:ℝ)^k)<=log (r:ℝ):=log_le_log (div_pos i e) C;rw[log_div i.ne' e.ne',log_pow] at B;have h1:=fR v N A;have E:(c:ℝ)<=(bx ((v-1)/(v+1)) N:ℝ):=by exact_mod_cast D
 have hk:(k:ℝ)*log 2<=(k:ℝ)*(8664339757/12500000000:ℝ):=cA fi (c4 k);linarith
lemma ef (r v:ℚ) (k:ℕ) (c:ℚ) (N:ℕ) (i:0 < r) (B:1<=v) (hr:r<=v/(2:ℚ)^k) (G:cD ((v-1)/(v+1)) N<=c) :log (r:ℝ)<=(c:ℝ)-(k:ℝ)*(6931471805589/10000000000000:ℝ):=by
 have A:(0:ℝ) < (v:ℝ):=by exact_mod_cast (lt_of_lt_of_le zero_lt_one B)
 have e:(0:ℝ) < (2:ℝ)^k:=by positivity
 have D:(0:ℝ) < (r:ℝ):=by exact_mod_cast i
 have E:(r:ℝ)<=(v:ℝ)/(2:ℝ)^k:=by exact_mod_cast hr
 have C:log (r:ℝ)<=log ((v:ℝ)/(2:ℝ)^k):=log_le_log D E;rw[log_div A.ne' e.ne',log_pow] at C;have h1:=fS v N B;have H:(cD ((v-1)/(v+1)) N:ℝ)<=(c:ℝ):=by exact_mod_cast G
 have hk:(k:ℝ)*(6931471805589/10000000000000:ℝ)<=(k:ℝ)*log 2:=cA jf (c4 k);linarith
lemma eA (r c:ℚ) (hr:0 < r) (i:c<=1-r⁻¹) :(c:ℝ)<=log (r:ℝ):=by
 have e:(0:ℝ) < (r:ℝ):=by exact_mod_cast hr
 have h1:=one_sub_inv_le_log_of_pos e;have A:(c:ℝ)<=1-(r:ℝ)⁻¹:=by exact_mod_cast i
 linarith
lemma gJ (r:ℚ) (k:ℕ) (hr:(1:ℚ)/(2:ℚ)^k<=r) :-(k:ℝ)*(8664339757/12500000000:ℝ)<=log (r:ℝ):=by
 have e:(0:ℝ) < (2:ℝ)^k:=by positivity
 have i:(((1:ℚ)/(2:ℚ)^k:ℚ):ℝ)<=(r:ℝ):=by exact_mod_cast hr
 push_cast at i;have A:=log_le_log (one_div_pos.mpr e) i;rw[one_div,log_inv,log_pow] at A;have hk:(k:ℝ)*log 2<=(k:ℝ)*(8664339757/12500000000:ℝ):=cA fi (c4 k);linarith
lemma gK (r:ℚ) (k:ℕ) (e:0 < r) (hr:r<=(2:ℚ)^k) :log (r:ℝ)<=(k:ℝ)*(8664339757/12500000000:ℝ):=by
 have A:(0:ℝ) < (r:ℝ):=by exact_mod_cast e
 have B:(r:ℝ)<=(2:ℝ)^k:=by exact_mod_cast hr
 have i:=log_le_log A B;rw[log_pow] at i;have hk:(k:ℝ)*log 2<=(k:ℝ)*(8664339757/12500000000:ℝ):=cA fi (c4 k);linarith
def M0:ℕ:=16560000000
def M1:ℕ:=4290000000
def M2:ℕ:=1950000000
def M3:ℕ:=7200000000
def bZ:ℕ:=30000000000
def bU:ℕ:=5778942449
def ay:ℚ:=1715298/100000
def dC:ℝ:=11267028221
def qQ (a b:ℚ):ℚ:=a*b*((1-a)⁻¹+(1-b)⁻¹)
def ax (a:ℚ):ℚ:=a*(1-a)
def cB:ℚ:=1715/100
def c5:ℚ:=367079643512/1000000000000
def dq:ℚ:=60080129645/1000000000000
def cS:ℚ:=39711435196/1000000000000
def dr:ℚ:=489440981517/1000000000000
def cm:ℚ:=17156/1000
def ds:ℚ:=441454136049/1000000000000
def cU:ℚ:=46506310153/1000000000000
def dt:ℚ:=73368366188/1000000000000
def c6:ℚ:=313337293257/1000000000000
def du (z a0 a1 a2 a3 aci acj:ℚ):ℚ:=z^12*((1/2-2*z*aci*acj)⁻¹)*(3*(1-z*qQ a0 a1)⁻¹)*(3*(1-z*qQ a2 a3)⁻¹)*(1-a0-a3)⁻¹*(1-a1-a2)⁻¹*((ax a0)^2*(ax a1)^2*(ax a2)^2*(ax a3)^2)⁻¹
lemma gM (z a0 a1 a2 a3 e i:ℚ) (B b1 b2 E G A:ℝ) (T:(0:ℝ) < (4*ax a0:ℚ)) (N:(0:ℝ) < (4*ax a1:ℚ)) (L:(0:ℝ) < (4*ax a2:ℚ)) (Q:(0:ℝ) < (4*ax a3:ℚ)) (V:(0:ℝ) < (ay/z:ℚ)) (D:(0:ℝ) < (du z a0 a1 a2 a3 e i:ℚ)) (hl0:B<=log ((4*ax a0:ℚ):ℝ)) (hl1:b1<=log ((4*ax a1:ℚ):ℝ)) (hl2:b2<=log ((4*ax a2:ℚ):ℝ)) (hl3:E<=log ((4*ax a3:ℚ):ℝ)) (C:log ((ay/z:ℚ):ℝ)<=G) (K:log ((du z a0 a1 a2 a3 e i:ℚ):ℝ)<=A) (H:(bU:ℝ)*G-(M0:ℝ)*B-(M1:ℝ)*b1-(M2:ℝ)*b2-(M3:ℝ)*E+A<=11267028220) :((ay/z:ℚ):ℝ)^bU*(((4*ax a0:ℚ):ℝ)^M0)⁻¹*(((4*ax a1:ℚ):ℝ)^M1)⁻¹*(((4*ax a2:ℚ):ℝ)^M2)⁻¹*(((4*ax a3:ℚ):ℝ)^M3)⁻¹*(du z a0 a1 a2 a3 e i:ℝ)<=exp 11267028220:=by rw[←log_le_iff_le_exp (by positivity)];rw[dn (by positivity) D.ne',dn (by positivity) (by positivity),dn (by positivity) (by positivity),dn (by positivity) (by positivity),dn (by positivity) (by positivity)];simp only[log_inv,log_pow];have m0:=cA hl0 (c4 M0);have m1:=cA hl1 (c4 M1);have m2:=cA hl2 (c4 M2);have m3:=cA hl3 (c4 M3);have U:=cA C (c4 bU);linarith
lemma jg :((ay/cB:ℚ):ℝ)^bU*(((4*ax c5:ℚ):ℝ)^M0)⁻¹*(((4*ax dq:ℚ):ℝ)^M1)⁻¹*(((4*ax cS:ℚ):ℝ)^M2)⁻¹*(((4*ax dr:ℚ):ℝ)^M3)⁻¹*(du cB c5 dq cS dr c5 cS:ℝ)<=exp 11267028220:=by
 refine gM cB c5 dq cS dr c5 cS _ _ _ _ (1737458383/10000000000000:ℝ) _ (by norm_num[ax,c5]) (by norm_num[ax,dq]) (by norm_num[ax,cS]) (by norm_num[ax,dr]) (by norm_num[ay,cB]) (by norm_num[du,qQ,ax,cB,c5,dq,cS,dr]) (ee _ (2323321788311/1250000000000) 1 (1239708831229/2000000000000) 11
   (by norm_num) (by norm_num[ax,c5]) (by norm_num[bx,cd]))
  (ee _ (4517640613347/2500000000000) 3 (5916991374891/10000000000000) 11 (by norm_num) (by norm_num[ax,dq]) (by norm_num[bx,cd]))
  (ee _ (2440603975083/2000000000000) 3 (1990983588861/10000000000000) 11 (by norm_num) (by norm_num[ax,cS]) (by norm_num[bx,cd]))
  (ee _ (9995540285147/5000000000000) 1 (6927011095987/10000000000000) 11 (by norm_num) (by norm_num[ax,dr]) (by norm_num[bx,cd]))
  (by
      have h1:=fS (ay/cB) 2 (by norm_num[ay,cB]);have h2:cD (((ay/cB)-1)/((ay/cB)+1)) 2<=(1737458383/10000000000000:ℚ):=(by norm_num[cD,bx,cd,ay,cB]);have e:(cD (((ay/cB)-1)/((ay/cB)+1)) 2:ℝ)<=((1737458383/10000000000000:ℚ):ℝ):=(by exact_mod_cast h2);push_cast at e;linarith)
  (gK _ 192 (by norm_num[du,qQ,ax,cB,c5,dq,cS,dr]) (by norm_num[du,qQ,ax,cB,c5,dq,cS,dr]))
  (by norm_num[M0,M1,M2,M3,bU])
lemma jh :((ay/cm:ℚ):ℝ)^bU*(((4*ax ds:ℚ):ℝ)^M0)⁻¹*(((4*ax cU:ℚ):ℝ)^M1)⁻¹*(((4*ax dt:ℚ):ℝ)^M2)⁻¹*(((4*ax c6:ℚ):ℝ)^M3)⁻¹*(du cm ds cU dt c6 cU c6:ℝ)<=exp 11267028220:=by
 refine gM cm ds cU dt c6 cU c6 _ _ _ _ (-(440118011/2500000000000:ℝ)) _ (by norm_num[ax,ds]) (by norm_num[ax,cU]) (by norm_num[ax,dt]) (by norm_num[ax,c6]) (by norm_num[ay,cm]) (by norm_num[du,qQ,ax,cm,ds,cU,dt,c6]) (ee _ (9862895272569/5000000000000) 1 (6793418512681/10000000000000) 11
   (by norm_num) (by norm_num[ax,ds]) (by norm_num[bx,cd]))
  (ee _ (886869465379/625000000000) 3 (3499461575709/10000000000000) 11 (by norm_num) (by norm_num[ax,cU]) (by norm_num[bx,cd]))
  (ee _ (679854490309/625000000000) 2 (10515892587/125000000000) 11 (by norm_num) (by norm_num[ax,dt]) (by norm_num[bx,cd]))
  (ee _ (1721256271291/1000000000000) 1 (169704504533/312500000000) 11 (by norm_num) (by norm_num[ax,c6]) (by norm_num[bx,cd]))
  (by
      have e:((ay/cm:ℚ):ℝ)=((cm/ay:ℚ):ℝ)⁻¹:=(by push_cast;field_simp);rw[e,log_inv];have h1:=fR (cm/ay) 2 (by norm_num[ay,cm]);have h2:(440118011/2500000000000:ℚ)<=bx (((cm/ay)-1)/((cm/ay)+1)) 2:=(by norm_num[bx,cd,ay,cm]);have i:((440118011/2500000000000:ℚ):ℝ)<=(bx (((cm/ay)-1)/((cm/ay)+1)) 2:ℝ):=(by exact_mod_cast h2);push_cast at i;linarith)
  (gK _ 189 (by norm_num[du,qQ,ax,cm,ds,cU,dt,c6]) (by norm_num[du,qQ,ax,cm,ds,cU,dt,c6]))
  (by norm_num[M0,M1,M2,M3,bU])
lemma ji:2*exp 11267028220<=exp dC:=by
 have h2:(2:ℝ)<=exp 1:=by linarith[add_one_le_exp (1:ℝ)]
 calc 2*exp 11267028220
   <=exp 1*exp 11267028220:=by nlinarith[exp_pos (11267028220:ℝ)]
   _=exp dC:=by rw[←exp_add];norm_num[dC]
noncomputable def dI (n01 u01 v01 RA01 RB01 n23 u23 v23 RA23 RB23 nc k0 g0 k1 g1 k2 g2 k3 g3:ℕ):ℝ:=((choose n01 u01:ℝ)*(choose (RA01-1) (u01-1):ℝ)*(choose (RB01-1) (v01-1):ℝ))*((choose n23 u23:ℝ)*(choose (RA23-1) (u23-1):ℝ)*(choose (RB23-1) (v23-1):ℝ))*((choose (2*nc) nc:ℝ)/((nc+1:ℕ):ℝ))*((k0:ℝ)/((2*g0-k0:ℕ):ℝ)*(choose (2*g0-k0) (g0-k0):ℝ))*((k1:ℝ)/((2*g1-k1:ℕ):ℝ)*(choose (2*g1-k1) (g1-k1):ℝ))*((k2:ℝ)/((2*g2-k2:ℕ):ℝ)*(choose (2*g2-k2) (g2-k2):ℝ))*((k3:ℝ)/((2*g3-k3:ℕ):ℝ)*(choose (2*g3-k3) (g3-k3):ℝ))
def dQ (a0 a1 a2 a3:ℚ) (n01 RA01 RB01 n23 RA23 RB23 nc k0 g0 k1 g1 k2 g2 k3 g3:ℕ):ℚ:=(1/5:ℚ)*((1:ℚ)/(n01+1:ℕ)*((1-a0)/(RA01:ℕ))*((1-a1)/(RB01:ℕ)))*((1:ℚ)/(n23+1:ℕ)*((1-a2)/(RA23:ℕ))*((1-a3)/(RB23:ℕ)))*((1:ℚ)/(((nc+1:ℕ):ℚ)*((2*nc+1:ℕ):ℚ)))*((k0:ℚ)/(((2*g0-k0:ℕ):ℚ)*((2*g0-k0+1:ℕ):ℚ)))*((k1:ℚ)/(((2*g1-k1:ℕ):ℚ)*((2*g1-k1+1:ℕ):ℚ)))*((k2:ℚ)/(((2*g2-k2:ℕ):ℚ)*((2*g2-k2+1:ℕ):ℚ)))*((k3:ℚ)/(((2*g3-k3:ℕ):ℚ)*((2*g3-k3+1:ℕ):ℚ)))
lemma gN (a0 a1 a2 a3 U X:ℚ) (e Y a4 C B i V a5 A D L:ℕ) (T K Q E Z G N H:ℕ) (h4:0 < a0) (e2:a0 < 1) (f3:0 < a1) (d6:a1 < 1) (h3:0 < a2) (ha2':a2 < 1) (h6:0 < a3) (e1:a3 < 1) (e4:0 < U) (e3:0 < X) (f1:(a0:ℝ)^T*(a1:ℝ)^Q*(a2:ℝ)^Z*(a3:ℝ)^N=((a0:ℝ)^(C+a4)*(a1:ℝ)^(Y+B))*((a2:ℝ)^(A+a5)*(a3:ℝ)^(V+D))*((U:ℝ)*(X:ℝ))^L) (fc:K<=M0) (h0:E<=M1) (e6:G<=M2) (h7:H<=M3) (c2:(1:ℝ)/((e+1:ℕ):ℝ)*((1-(a0:ℝ))/(C:ℝ))*((1-(a1:ℝ))/(B:ℝ))*(((qQ a0 a1:ℚ):ℝ)^e/((a0:ℝ)^(C+a4)*(a1:ℝ)^(Y+B)))<=(choose e Y:ℝ)*(choose (C-1) (Y-1):ℝ)*(choose (B-1) (a4-1):ℝ)) (c3:(1:ℝ)/((i+1:ℕ):ℝ)*((1-(a2:ℝ))/(A:ℝ))*((1-(a3:ℝ))/(D:ℝ))*(((qQ a2 a3:ℚ):ℝ)^i/((a2:ℝ)^(A+a5)*(a3:ℝ)^(V+D)))<=(choose i V:ℝ)*(choose (A-1) (V-1):ℝ)*(choose (D-1) (a5-1):ℝ)) (hd:(T:ℝ)/(((2*K-T:ℕ):ℝ)*((2*K-T+1:ℕ):ℝ))*((a0:ℝ)^T/((ax a0:ℚ):ℝ)^K)<=(T:ℝ)/((2*K-T:ℕ):ℝ)*(choose (2*K-T) (K-T):ℝ)) (h5:(Q:ℝ)/(((2*E-Q:ℕ):ℝ)*((2*E-Q+1:ℕ):ℝ))*((a1:ℝ)^Q/((ax a1:ℚ):ℝ)^E)<=(Q:ℝ)/((2*E-Q:ℕ):ℝ)*(choose (2*E-Q) (E-Q):ℝ)) (f2:(Z:ℝ)/(((2*G-Z:ℕ):ℝ)*((2*G-Z+1:ℕ):ℝ))*((a2:ℝ)^Z/((ax a2:ℚ):ℝ)^G)<=(Z:ℝ)/((2*G-Z:ℕ):ℝ)*(choose (2*G-Z) (G-Z):ℝ)) (hc:(N:ℝ)/(((2*H-N:ℕ):ℝ)*((2*H-N+1:ℕ):ℝ))*((a3:ℝ)^N/((ax a3:ℚ):ℝ)^H)<=(N:ℝ)/((2*H-N:ℕ):ℝ)*(choose (2*H-N) (H-N):ℝ)) :(dQ a0 a1 a2 a3 e C B i A D L T K Q E Z G N H:ℝ)*((ay*qQ a0 a1:ℚ):ℝ)^e*((ay*qQ a2 a3:ℚ):ℝ)^i*((4*ay*U*X:ℚ):ℝ)^L*(((4*ax a0:ℚ):ℝ)^K)⁻¹*(((4*ax a1:ℚ):ℝ)^E)⁻¹*(((4*ax a2:ℚ):ℝ)^G)⁻¹*(((4*ax a3:ℚ):ℝ)^H)⁻¹*((4:ℝ)^((M0-K)+(M1-E)+(M2-G)+(M3-H)))⁻¹<=dI e Y a4 C B i V a5 A D L T K Q E Z G N H/5*(ay:ℝ)^(e+i+L)/(4:ℝ)^bZ:=by
 have hh:(0:ℝ) < a0:=by exact_mod_cast h4
 have ha0R':(0:ℝ) < 1-(a0:ℝ):=by
  have:(a0:ℝ) < 1:=by exact_mod_cast e2
  linarith
 have hj:(0:ℝ) < a1:=by exact_mod_cast f3
 have ha1R':(0:ℝ) < 1-(a1:ℝ):=by
  have:(a1:ℝ) < 1:=by exact_mod_cast d6
  linarith
 have hi:(0:ℝ) < a2:=by exact_mod_cast h3
 have ha2R':(0:ℝ) < 1-(a2:ℝ):=by
  have:(a2:ℝ) < 1:=by exact_mod_cast ha2'
  linarith
 have hg:(0:ℝ) < a3:=by exact_mod_cast h6
 have ha3R':(0:ℝ) < 1-(a3:ℝ):=by
  have:(a3:ℝ) < 1:=by exact_mod_cast e1
  linarith
 have hf:(0:ℝ) < U:=by exact_mod_cast e4
 have he:(0:ℝ) < X:=by exact_mod_cast e3
 have hp:(0:ℝ) < (ax a0:ℚ):=by unfold ax;push_cast;positivity
 have hq:(0:ℝ) < (ax a1:ℚ):=by unfold ax;push_cast;positivity
 have hn:(0:ℝ) < (ax a2:ℚ):=by unfold ax;push_cast;positivity
 have hm:(0:ℝ) < (ax a3:ℚ):=by unfold ax;push_cast;positivity
 have hl:(0:ℝ) < (qQ a0 a1:ℚ):=by unfold qQ;push_cast;positivity
 have hk:(0:ℝ) < (qQ a2 a3:ℚ):=by unfold qQ;push_cast;positivity
 have e0:=jc L;have h12:=mul_le_mul c2 c3 (by positivity) (by positivity);have e5:=mul_le_mul h12 e0 (by positivity) (by positivity);have d3:=mul_le_mul e5 hd (by positivity) (by positivity);have d1:=mul_le_mul d3 h5 (by positivity) (by positivity);have bs:=mul_le_mul d1 f2 (by positivity) (by positivity);have b3:=mul_le_mul bs hc (by positivity) (by positivity);have h8:(0:ℝ) < (ay:ℝ):=by norm_num[ay]
 have cs:0<=(1/5:ℝ)*(ay:ℝ)^(e+i+L)/(4:ℝ)^bZ:=by positivity
 have d5:=dX b3 cs;have d4:bZ=(K+E+G+H)+((M0-K)+(M1-E)+(M2-G)+(M3-H)):=by dsimp only[bZ,M0,M1,M2,M3] at fc h0 e6 h7 ⊢;omega
 have b5:(4:ℝ)^bZ=(4:ℝ)^K*(4:ℝ)^E*(4:ℝ)^G*(4:ℝ)^H*(4:ℝ)^((M0-K)+(M1-E)+(M2-G)+(M3-H)):=by rw[d4,pow_add,pow_add,pow_add,pow_add]
 have b6:(ay:ℝ)^(e+i+L)=(ay:ℝ)^e*(ay:ℝ)^i*(ay:ℝ)^L:=by rw[pow_add,pow_add]
 have b0:dI e Y a4 C B i V a5 A D L T K Q E Z G N H*((1/5:ℝ)*(ay:ℝ)^(e+i+L)/(4:ℝ)^bZ)=dI e Y a4 C B i V a5 A D L T K Q E Z G N H/5*(ay:ℝ)^(e+i+L)/(4:ℝ)^bZ:=by ring
 rw[←b0];refine le_trans ?_ d5;apply le_of_eq;have bz:∀(x:ℝ) (g:ℕ),((4*x)^g)⁻¹=((4:ℝ)^g)⁻¹*(x^g)⁻¹:=by intro x g;rw[mul_pow,mul_inv]
 have d0 :(((ay*qQ a0 a1:ℚ):ℝ)^e)=(ay:ℝ)^e*((qQ a0 a1:ℚ):ℝ)^e:=by rw[Rat.cast_mul,mul_pow]
 have b4 :(((ay*qQ a2 a3:ℚ):ℝ)^i)=(ay:ℝ)^i*((qQ a2 a3:ℚ):ℝ)^i:=by rw[Rat.cast_mul,mul_pow]
 have b7 :(((4*ay*U*X:ℚ):ℝ)^L)=(4:ℝ)^L*(ay:ℝ)^L*((U:ℝ)*(X:ℝ))^L:=by push_cast;rw[show 4*(ay:ℝ)*(U:ℝ)*(X:ℝ)=(4*(ay:ℝ))*((U:ℝ)*(X:ℝ)) by ring,mul_pow,mul_pow]
 have d2:((4:ℝ)^bZ)⁻¹=((4:ℝ)^K)⁻¹*((4:ℝ)^E)⁻¹*((4:ℝ)^G)⁻¹*((4:ℝ)^H)⁻¹*((4:ℝ)^((M0-K)+(M1-E)+(M2-G)+(M3-H)))⁻¹:=by rw[b5,mul_inv,mul_inv,mul_inv,mul_inv]
 have c1:(a0:ℝ)^(C+a4)*(a1:ℝ)^(Y+B)≠0:=by positivity
 have c0:(a2:ℝ)^(A+a5)*(a3:ℝ)^(V+D)≠0:=by positivity
 have a6 :((a0:ℝ)^T*(a1:ℝ)^Q*(a2:ℝ)^Z*(a3:ℝ)^N)*((a0:ℝ)^(C+a4)*(a1:ℝ)^(Y+B))⁻¹*((a2:ℝ)^(A+a5)*(a3:ℝ)^(V+D))⁻¹=((U:ℝ)*(X:ℝ))^L:=by rw[f1];field_simp[c1,c0]
 have a7:∀(a:ℚ) (g:ℕ),(((4*ax a:ℚ):ℝ)^g)⁻¹=((4:ℝ)^g)⁻¹*(((ax a:ℚ):ℝ)^g)⁻¹:=by intro a g;rw[Rat.cast_mul,Rat.cast_ofNat,bz]
 rw[d0,b4,b7,a7,a7,a7,a7,←a6,div_eq_mul_inv _ ((4:ℝ)^bZ),d2,b6];simp only[dQ,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_sub,Rat.cast_natCast,Rat.cast_ofNat];simp only[div_eq_mul_inv,mul_inv];ring
def bK:ℚ:=367077738331/1000000000000
def cv:ℚ:=60070362883/1000000000000
def bL:ℚ:=39704742170/1000000000000
def cw:ℚ:=489440147425/1000000000000
def fj:ℚ:=dQ bK cv bL cw 3915141221 3696617994 1676156742 183183540 66215311 234247344 1683561938 6955649331 16559999999 4015828564 4289999998 1869374539 1949999999 297833594 7199999964
lemma gO (a0 a1 a2 a3 G L pl:ℚ) (e N Q i K V T k0 D k1 A k2 C k3 B U:ℕ) (H:dQ a0 a1 a2 a3 e N Q i K V T k0 D k1 A k2 C k3 B=pl) (a7:(M0-D)+(M1-A)+(M2-C)+(M3-B)=U) (c1:(0:ℝ) < (pl:ℚ)) (b3:(0:ℝ) < (ay*qQ a0 a1:ℚ)) (b6:(0:ℝ) < (ay*qQ a2 a3:ℚ)) (bz:(0:ℝ) < (4*ay*G*L:ℚ)) (b7:(0:ℝ) < (4*ax a0:ℚ)) (bs:(0:ℝ) < (4*ax a1:ℚ)) (c0:(0:ℝ) < (4*ax a2:ℚ)) (c2:(0:ℝ) < (4*ax a3:ℚ)) {X E a4 l0 l1 l2 l3 a5:ℝ} (Y:X<=log ((ay*qQ a0 a1:ℚ):ℝ)) (Z:E<=log ((ay*qQ a2 a3:ℚ):ℝ)) (a6:a4<=log ((4*ay*G*L:ℚ):ℝ)) (hl0:log ((4*ax a0:ℚ):ℝ)<=l0) (hl1:log ((4*ax a1:ℚ):ℝ)<=l1) (hl2:log ((4*ax a2:ℚ):ℝ)<=l2) (hl3:log ((4*ax a3:ℚ):ℝ)<=l3) (b5:a5<=log ((pl:ℚ):ℝ)) (b4:dC < a5+(e:ℝ)*X+(i:ℝ)*E+(T:ℝ)*a4 - (D:ℝ)*l0-(A:ℝ)*l1-(C:ℝ)*l2-(B:ℝ)*l3 - (U:ℝ)*(2*(8664339757/12500000000:ℝ))) :exp dC < ((dQ a0 a1 a2 a3 e N Q i K V T k0 D k1 A k2 C k3 B:ℚ):ℝ)*((ay*qQ a0 a1:ℚ):ℝ)^e*((ay*qQ a2 a3:ℚ):ℝ)^i*((4*ay*G*L:ℚ):ℝ)^T*(((4*ax a0:ℚ):ℝ)^D)⁻¹*(((4*ax a1:ℚ):ℝ)^A)⁻¹*(((4*ax a2:ℚ):ℝ)^C)⁻¹*(((4*ax a3:ℚ):ℝ)^B)⁻¹*((4:ℝ)^((M0-D)+(M1-A)+(M2-C)+(M3-B)))⁻¹:=by
 rw[H,a7,←lt_log_iff_exp_lt (by positivity)];rw[dn (by positivity) (by positivity),dn (by positivity) (by positivity),dn (by positivity) (by positivity),dn (by positivity) (by positivity),dn (by positivity) (by positivity),dn (by positivity) (by positivity),dn (by positivity) (by positivity),dn (by positivity) (by positivity)];simp only[log_inv,log_pow];have b0:log 4<=2*(8664339757/12500000000:ℝ):=by rw[show (4:ℝ)=(2:ℝ)^2 by norm_num,log_pow];push_cast;linarith[fi]
 have m1:=cA Y (c4 e);have m2:=cA Z (c4 i);have m3:=cA a6 (c4 T);have m4:=cA hl0 (c4 D);have m5:=cA hl1 (c4 A);have m6:=cA hl2 (c4 C);have m7:=cA hl3 (c4 B);have m8:=cA b0 (c4 U);linarith
lemma fk (n u v e i:ℕ) (a b:ℚ) (U:0 < a) (K:a < 1) (V:0 < b) (H:b < 1) (T:u+v=n) (hu1:1<=u) (Q:1<=v) (L:u<=e) (N:v<=i) (G:(u:ℚ)<=(n+1:ℚ)*((1-a)⁻¹/((1-a)⁻¹+(1-b)⁻¹))) (E:(n+1:ℚ)*((1-a)⁻¹/((1-a)⁻¹+(1-b)⁻¹))<=(u+1:ℚ)) (A:((u-1:ℕ):ℚ)<=(e:ℚ)*(1-a)) (D:(e:ℚ)*(1-a)<=((u-1:ℕ)+1:ℚ)) (B:((v-1:ℕ):ℚ)<=(i:ℚ)*(1-b)) (C:(i:ℚ)*(1-b)<=((v-1:ℕ)+1:ℚ)) :(1:ℝ)/((n+1:ℕ):ℝ)*((1-(a:ℝ))/(e:ℝ))*((1-(b:ℝ))/(i:ℝ))*(((qQ a b:ℚ):ℝ)^n/((a:ℝ)^(e+v)*(b:ℝ)^(u+i)))<=(choose n u:ℝ)*(choose (e-1) (u-1):ℝ)*(choose (i-1) (v-1):ℝ):=by have h:=je n u v e i (a:=(a:ℝ)) (b:=(b:ℝ)) (by exact_mod_cast U) (by exact_mod_cast K) (by exact_mod_cast V) (by exact_mod_cast H) T hu1 Q L N (by exact_mod_cast G) (by exact_mod_cast E) (by exact_mod_cast A) (by exact_mod_cast D) (by exact_mod_cast B) (by exact_mod_cast C);simpa only[qQ,Rat.cast_mul,Rat.cast_add,Rat.cast_inv,Rat.cast_sub,Rat.cast_one] using h
lemma eg (k g:ℕ) (a:ℚ) (e:0 < a) (i:a < 1) (hk:1<=k) (A:k<=g) (B:((g-k:ℕ):ℚ)<=((2*g-k:ℕ)+1:ℚ)*a) (C:((2*g-k:ℕ)+1:ℚ)*a<=((g-k:ℕ)+1:ℚ)) :(k:ℝ)/(((2*g-k:ℕ):ℝ)*((2*g-k+1:ℕ):ℝ))*((a:ℝ)^k/((ax a:ℚ):ℝ)^g)<=(k:ℝ)/((2*g-k:ℕ):ℝ)*(choose (2*g-k) (g-k):ℝ):=by have h:=jd k g (a:=(a:ℝ)) (by exact_mod_cast e) (by exact_mod_cast i) hk A (by exact_mod_cast B) (by exact_mod_cast C);simpa only[ax,Rat.cast_mul,Rat.cast_sub,Rat.cast_one] using h
lemma jj :exp dC < dI 3915141221 2339671822 1575469399 3696617994 1676156742 183183540 63586250 119597290 66215311 234247344 1683561938 6955649331 16559999999 4015828564 4289999998 1869374539 1949999999 297833594 7199999964/5*(ay:ℝ)^(3915141221+183183540+1683561938)/(4:ℝ)^bZ:=by
 have e:0 < bK:=by norm_num[bK]
 have A:bK < 1:=by norm_num[bK]
 have E:0 < cv:=by norm_num[cv]
 have B:cv < 1:=by norm_num[cv]
 have i:0 < bL:=by norm_num[bL]
 have D:bL < 1:=by norm_num[bL]
 have C:0 < cw:=by norm_num[cw]
 have G:cw < 1:=by norm_num[cw]
 refine lt_of_lt_of_le ?_ (gN bK cv bL cw bK bL 3915141221 2339671822 1575469399 3696617994 1676156742 183183540 63586250 119597290 66215311 234247344 1683561938 6955649331 16559999999 4015828564 4289999998 1869374539 1949999999 297833594 7199999964 e A E B i D C G e i (by
      rw[mul_pow,show (bK:ℝ)^6955649331=(bK:ℝ)^(3696617994+1575469399)*(bK:ℝ)^1683561938 by rw[←pow_add],show (bL:ℝ)^1869374539=(bL:ℝ)^(66215311+119597290)*(bL:ℝ)^1683561938 by rw[←pow_add]]
      ring)
  (by norm_num[M0]) (by norm_num[M1]) (by norm_num[M2]) (by norm_num[M3])
  (fk _ _ _ _ _ _ _ e A E B (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num[bK,cv]) (by norm_num[bK,cv]) (by norm_num[bK]) (by norm_num[bK]) (by norm_num[cv]) (by norm_num[cv]))
  (fk _ _ _ _ _ _ _ i D C G (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num[bL,cw]) (by norm_num[bL,cw]) (by norm_num[bL]) (by norm_num[bL]) (by norm_num[cw]) (by norm_num[cw]))
  (eg _ _ _ e A (by norm_num) (by norm_num) (by norm_num[bK]) (by norm_num[bK]))
  (eg _ _ _ E B (by norm_num) (by norm_num) (by norm_num[cv]) (by norm_num[cv]))
  (eg _ _ _ i D (by norm_num) (by norm_num) (by norm_num[bL]) (by norm_num[bL]))
  (eg _ _ _ C G (by norm_num) (by norm_num) (by norm_num[cw]) (by norm_num[cw])))
 exact gO bK cv bL cw bK bL fj 3915141221 3696617994 1676156742 183183540 66215311 234247344 1683561938 6955649331 16559999999 4015828564 4289999998 1869374539 1949999999 297833594 7199999964 40 rfl (by norm_num[M0,M1,M2,M3]) (by norm_num[fj,dQ,bK,cv,bL,cw]) (by norm_num[ay,qQ,bK,cv]) (by norm_num[ay,qQ,bL,cw]) (by norm_num[ay,bK,bL]) (by norm_num[ax,bK]) (by norm_num[ax,cv]) (by norm_num[ax,bL]) (by norm_num[ax,cw]) (eA _ (-53/5000000000000) (by norm_num[ay,qQ,bK,cv]) (by norm_num[ay,qQ,bK,cv])) (eA _ (-203/10000000000000) (by norm_num[ay,qQ,bL,cw]) (by norm_num[ay,qQ,bL,cw])) (eA _ (-197/10000000000000) (by norm_num[ay,bK,bL]) (by norm_num[ay,bK,bL])) (ef _ (290414590441/156250000000) 1 (49588178851/80000000000) 11
   (by norm_num[ax,bK]) (by norm_num) (by norm_num[ax,bK]) (by norm_num[cD,bx,cd]))
  (ef _ (9033906301777/5000000000000) 3 (591546953013/1000000000000) 11 (by norm_num[ax,cv]) (by norm_num) (by norm_num[ax,cv]) (by norm_num[cD,bx,cd]))
  (ef _ (12201048198149/10000000000000) 3 (497341932339/2500000000000) 11 (by norm_num[ax,bL]) (by norm_num) (by norm_num[ax,bL]) (by norm_num[cD,bx,cd]))
  (ef _ (78090152973/39062500000) 1 (6927010391081/10000000000000) 11 (by norm_num[ax,cw]) (by norm_num) (by norm_num[ax,cw]) (by norm_num[cD,bx,cd]))
  (gJ fj 382 (by rw[show (382:ℕ)=191+191 by rfl,pow_add];norm_num[fj,dQ,bK,cv,bL,cw]))
  (by norm_num[dC])
def cx:ℚ:=441455470341/1000000000000
def bM:ℚ:=46514146309/1000000000000
def cy:ℚ:=73380184663/1000000000000
def bN:ℚ:=313339663595/1000000000000
def fl:ℚ:=dQ cx bM cy bN 2316805017 2615684855 897578653 1737028481 797879904 1452970410 1722164702 3471513404 16559999996 4080719823 4289999999 1795577055 1949999999 3914466442 7199999999
lemma jk :exp dC < dI 2316805017 1460976468 855828549 2615684855 897578653 1737028481 739331330 997697151 797879904 1452970410 1722164702 3471513404 16559999996 4080719823 4289999999 1795577055 1949999999 3914466442 7199999999/5*(ay:ℝ)^(2316805017+1737028481+1722164702)/(4:ℝ)^bZ:=by
 have A:0 < cx:=by norm_num[cx]
 have B:cx < 1:=by norm_num[cx]
 have i:0 < bM:=by norm_num[bM]
 have C:bM < 1:=by norm_num[bM]
 have E:0 < cy:=by norm_num[cy]
 have D:cy < 1:=by norm_num[cy]
 have e:0 < bN:=by norm_num[bN]
 have G:bN < 1:=by norm_num[bN]
 refine lt_of_lt_of_le ?_ (gN cx bM cy bN bM bN 2316805017 1460976468 855828549 2615684855 897578653 1737028481 739331330 997697151 797879904 1452970410 1722164702 3471513404 16559999996 4080719823 4289999999 1795577055 1949999999 3914466442 7199999999 A B i C E D e G i e (by
      rw[mul_pow,show (bM:ℝ)^4080719823=(bM:ℝ)^(1460976468+897578653)*(bM:ℝ)^1722164702 by rw[←pow_add],show (bN:ℝ)^3914466442=(bN:ℝ)^(739331330+1452970410)*(bN:ℝ)^1722164702 by rw[←pow_add]]
      ring)
  (by norm_num[M0]) (by norm_num[M1]) (by norm_num[M2]) (by norm_num[M3])
  (fk _ _ _ _ _ _ _ A B i C (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num[cx,bM]) (by norm_num[cx,bM]) (by norm_num[cx]) (by norm_num[cx]) (by norm_num[bM]) (by norm_num[bM]))
  (fk _ _ _ _ _ _ _ E D e G (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num[cy,bN]) (by norm_num[cy,bN]) (by norm_num[cy]) (by norm_num[cy]) (by norm_num[bN]) (by norm_num[bN]))
  (eg _ _ _ A B (by norm_num) (by norm_num) (by norm_num[cx]) (by norm_num[cx]))
  (eg _ _ _ i C (by norm_num) (by norm_num) (by norm_num[bM]) (by norm_num[bM]))
  (eg _ _ _ E D (by norm_num) (by norm_num) (by norm_num[cy]) (by norm_num[cy]))
  (eg _ _ _ e G (by norm_num) (by norm_num) (by norm_num[bN]) (by norm_num[bN])))
 exact gO cx bM cy bN bM bN fl 2316805017 2615684855 897578653 1737028481 797879904 1452970410 1722164702 3471513404 16559999996 4080719823 4289999999 1795577055 1949999999 3914466442 7199999999 7 rfl (by norm_num[M0,M1,M2,M3]) (by norm_num[fl,dQ,cx,bM,cy,bN]) (by norm_num[ay,qQ,cx,bM]) (by norm_num[ay,qQ,cy,bN]) (by norm_num[ay,bM,bN]) (by norm_num[ax,cx]) (by norm_num[ax,bM]) (by norm_num[ax,cy]) (by norm_num[ax,bN]) (eA _ (-37/2500000000000) (by norm_num[ay,qQ,cx,bM]) (by norm_num[ay,qQ,cx,bM])) (eA _ (-149/10000000000000) (by norm_num[ay,qQ,cy,bN]) (by norm_num[ay,qQ,cy,bN])) (eA _ (-67/5000000000000) (by norm_num[ay,bM,bN]) (by norm_num[ay,bM,bN])) (ef _ (19725803043761/10000000000000) 1 (679342484887/1000000000000) 11
   (by norm_num[ax,cx]) (by norm_num) (by norm_num[ax,cx]) (by norm_num[cD,bx,cd]))
  (ef _ (14192185760687/10000000000000) 3 (1750532108001/5000000000000) 11 (by norm_num[ax,bM]) (by norm_num) (by norm_num[ax,bM]) (by norm_num[cD,bx,cd]))
  (ef _ (2719821326473/2500000000000) 2 (168550914959/2000000000000) 11 (by norm_num[ax,cy]) (by norm_num) (by norm_num[ax,cy]) (by norm_num[cD,bx,cd]))
  (ef _ (8606316752527/5000000000000) 1 (1357646318289/2500000000000) 11 (by norm_num[ax,bN]) (by norm_num) (by norm_num[ax,bN]) (by norm_num[cD,bx,cd]))
  (gJ fl 386 (by rw[show (386:ℕ)=193+193 by rfl,pow_add];norm_num[fl,dQ,cx,bM,cy,bN]))
  (by norm_num[dC])
instance decidableIsDiag (n:ℕ) (d:aK n):Decidable (IsDiag n d):=by unfold IsDiag;infer_instance
instance decidableCrosses {n:ℕ} (d e:aK n):Decidable (Crosses d e):=by unfold Crosses;infer_instance
lemma eB {n:ℕ} {d e:aK n}:Crosses d e->Crosses e d:=by rintro (h|h);exact ac h;exact ab h
lemma eS {n:ℕ} (d:aK n):¬Crosses d d:=by rintro (⟨h1,_,_⟩|⟨h1,_,_⟩)<;>exact lt_irrefl _ h1
lemma b8 {n:ℕ} {d:aK n} (h:IsDiag n d):d.1 < d.2:=by exact au.mpr (by have:=h.1;omega)
lemma aV {n:ℕ} {T U:Tri n} (i:T.1⊆U.1):T=U:=by apply cN;apply Subset.antisymm i;intro d A;by_contra C;obtain⟨e,D,B⟩:=T.2.2.2 d (U.2.1 d A) C;exact U.2.2.1 d A e (i D) B
lemma eT {n:ℕ} {T:Tri n} {w:Fin n} (E:0 < w.val) (G:w.val+1 < n) (C:(⟨w.val-1,by omega⟩,⟨w.val+1,by omega⟩)∈T.1) :∀d∈T.1,d.1≠w/\d.2≠w:=by
 intro d D;have i:=T.2.1 d D;have h12:=i.1;have A:=T.2.2.1 d D _ C;constructor
 . intro e;have B:d.1.val=w.val:=af Fin.val e;apply A;right;refine⟨?_,?_,?_⟩<;>simp only[au]<;>omega
 . intro e;have B:d.2.val=w.val:=af Fin.val e;apply A;left;refine⟨?_,?_,?_⟩<;>simp only[au]<;>omega
lemma fT {n:ℕ} (T:Tri n) {u v:Fin n} (d3:u.val+2<=v.val) (V:IsDiag n (u,v)\/u.val+3<=v.val) (b4:∀d∈T.1,¬Crosses (u,v) d) :∃(w:Fin n) (d0:0 < w.val) (d1:w.val+1 < n),u.val < w.val/\w.val < v.val/\(⟨w.val-1,by omega⟩,⟨w.val+1,by omega⟩)∈T.1:=by
 let S:bf (aK n):=
  T.1.filter (fun d=>u.val<=d.1.val/\d.2.val<=v.val/\d≠(u,v))
 by_cases hS:S.Nonempty
 . obtain⟨d,a6,Z⟩:=exists_min_image S (fun d=>d.2.val-d.1.val) hS
   have X:d∈T.1:=(ar a6).1;have c1:u.val<=d.1.val:=(ar a6).2.1;have d2:d.2.val<=v.val:=(ar a6).2.2.1;have a7:=T.2.1 d X;have b3:d.2.val-d.1.val=2:=by
    by_contra bs;have b6:d.1.val+3<=d.2.val:=(by have:=a7.1;omega);let i:aK n:=(d.1,⟨d.1.val+2,by omega⟩)
    have G:IsDiag n i:=by
     refine⟨by simp[i],?_⟩
     intro ⟨h0,H⟩;simp only[i] at h0 H
     have:=d.2.isLt;omega
    by_cases K:i∈T.1
    . have c0:i∈S:=by
       refine bd ⟨K,c1,by simp[i];omega,?_⟩
       intro D;have:i.2.val=v.val:=aC D;simp only[i] at this;omega
      have b5:=Z i c0;simp only[i] at b5;omega
    . obtain⟨e,A,L⟩:=T.2.2.2 i G K;have a4:=T.2.2.1 d X e A;have a5:=T.2.1 e A;rcases L with ⟨E,B,C⟩|⟨E,B,C⟩
      . simp only[i,au] at E B C;have he1:e.1.val=d.1.val+1:=(by omega);have Q:e.2.val<=d.2.val:=by
         by_contra hgt;apply a4;left;refine⟨?_,?_,?_⟩<;>simp only[au]<;>omega
        have bz:e∈S:=by
         refine bd ⟨A,by omega,by omega,?_⟩
         intro D;have:e.1.val=u.val:=aB D;omega
        have b5:=Z e bz;omega
      . simp only[i,au] at E B C;have he2:e.2.val=d.1.val+1:=(by omega);apply a4;right;refine⟨?_,?_,?_⟩<;>simp only[au]<;>omega
   have cs:=d.2.isLt;have c2:=d.1.isLt;refine⟨⟨d.1.val+1,by omega⟩,by simp,by simp;omega,by simp;omega,by simp;omega,?_⟩
   convert X using 1
   ext<;>(simp;try omega)
 . have N:∀d∈T.1,¬(u.val<=d.1.val/\d.2.val<=v.val/\d≠(u,v)):=by
    intro d hd h;exact hS ⟨d,bd ⟨hd,h⟩⟩
   have b3:v.val-u.val=2:=by
    by_contra bs;have b6:u.val+3<=v.val:=(by omega);let i:aK n:=(u,⟨u.val+2,by omega⟩)
    have G:IsDiag n i:=by
     refine⟨by simp[i],?_⟩
     intro ⟨h0,H⟩;simp only[i] at h0 H
     have:=v.isLt;omega
    have K:i∉T.1:=by
     intro hc;apply N i hc;refine⟨aw,by simp[i];omega,?_⟩
     intro D;have:i.2.val=v.val:=aC D;simp only[i] at this;omega
    obtain⟨e,A,L⟩:=T.2.2.2 i G K;have Y:=b4 e A;have a5:=T.2.1 e A;rcases L with ⟨E,B,C⟩|⟨E,B,C⟩
    . simp only[i,au] at E B C;have he1:e.1.val=u.val+1:=(by omega);have Q:e.2.val<=v.val:=by
       by_contra hgt;apply Y;left;refine⟨?_,?_,?_⟩<;>simp only[au]<;>omega
      apply N e A;refine⟨by omega,Q,?_⟩
      intro D;have:e.1.val=u.val:=aB D;omega
    . simp only[i,au] at E B C;have he2:e.2.val=u.val+1:=(by omega);apply Y;right;refine⟨?_,?_,?_⟩<;>simp only[au]<;>omega
   have b0:IsDiag n (u,v):=by
    rcases V with h|h
    . exact h
    . omega
   have U:(u,v)∈T.1:=(by by_contra b7;obtain⟨e,A,L⟩:=T.2.2.2 (u,v) b0 b7;exact b4 e A L);have c3:=v.isLt;refine⟨⟨u.val+1,by omega⟩,by simp,by simp;omega,by simp,by simp;omega,?_⟩
   convert U using 1
   ext<;>(simp;try omega)
def J {N n:ℕ} (φ:Fin N->Fin n) (d:aK N):aK n:=(φ d.1,φ d.2)
def bO {N n:ℕ} (φ:Fin N->Fin n) (T:bf (aK N)) :bf (aK n):=(T.image (J φ)).filter (IsDiag n)
def aO (n:ℕ) (k:Fin n) (i:Fin (n+1)):Fin n:=if h:i.val<=k.val then ⟨i.val,by omega⟩ else ⟨i.val-1,by omega⟩
lemma aR (n:ℕ) (k:Fin n) (i:Fin (n+1)) :(aO n k i).val=if i.val<=k.val then i.val else i.val-1:=by unfold aO;split_ifs<;>rfl
lemma dv (n:ℕ) (k:Fin n):cu (aO n k):=by intro a b e;simp only[bb,aR] at e ⊢;split_ifs<;>omega
lemma dS (n:ℕ) (k:Fin n):cz (aO n k):=by
 intro y;by_cases h:y.val<=k.val
 . refine⟨⟨y.val,by omega⟩,?_⟩
   ext;simp[aR,h]
 . refine⟨⟨y.val+1,by omega⟩,?_⟩
   ext;simp only[aR];split_ifs<;>omega
lemma jl {N n:ℕ} {φ:Fin N->Fin n} (B:cu φ) (D:cz φ) (A:0 < N) (i:0 < n) :φ ⟨0,A⟩=⟨0,i⟩:=by obtain⟨x,C⟩:=D ⟨0,i⟩;have e:φ ⟨0,A⟩<=φ x:=B (by simp[bb]);rw[C] at e;exact cZ e (by simp[bb])
lemma jm {N n:ℕ} {φ:Fin N->Fin n} (i:cu φ) (B:cz φ) (D:0 < N) (C:0 < n) :φ ⟨N-1,by omega⟩=⟨n-1,by omega⟩:=by
 obtain⟨x,A⟩:=B ⟨n-1,by omega⟩
 have e:φ x<=φ ⟨N-1,by omega⟩:=i (by simp[bb];omega)
 rw[A] at e;exact cZ (by simp[bb];omega) e
lemma gP {N n:ℕ} {φ:Fin N->Fin n} (i:cu φ) (B:cz φ) {d:aK N} (h:IsDiag n (J φ d)) :IsDiag N d:=by
 have A:0 < N:=lt_of_le_of_lt (Nat.zero_le _) d.1.isLt;have C:0 < n:=lt_of_le_of_lt (Nat.zero_le _) (φ d.1).isLt;have G:(φ d.1).val+2<=(φ d.2).val:=h.1;have H:(φ d.2).val < n:=(φ d.2).isLt;obtain⟨w,D⟩:=B ⟨(φ d.1).val+1,by omega⟩
 have h1:d.1 < w:=by
  by_contra e;push Not at e
  have:=i e;rw[D] at this;simp only[bb] at this;omega
 have h2:w < d.2:=by
  by_contra e;push Not at e
  have:=i e;rw[D] at this;simp only[bb] at this;omega
 have L:d.1.val < w.val:=au.mp h1;have K:w.val < d.2.val:=au.mp h2;refine⟨by omega,?_⟩
 rintro⟨h0,E⟩;apply h.2;have h0':d.1=⟨0,A⟩:=by ext;exact h0
 have hlast':d.2=⟨N-1,by omega⟩:=by ext;simp;omega
 simp only[J,h0',hlast',jl i B A C,jm i B A C];exact⟨trivial,by omega⟩
lemma gQ {N M n:ℕ} {φ:Fin M->Fin n} {ψ:Fin N->Fin M} (A:cu φ) (B:cz φ) :∀T:bf (aK N),bO φ (bO ψ T)=bO (φ∘ψ) T:=by
 intro T;ext e;simp only[bO,bD,bc,J,Function.comp_apply];constructor
 . rintro⟨⟨d',⟨⟨d,i,rfl⟩,_⟩,rfl⟩,he⟩;exact⟨⟨d,i,rfl⟩,he⟩
 . rintro⟨⟨d,i,rfl⟩,he⟩;have hd':IsDiag M (ψ d.1,ψ d.2):=gP A B he;exact⟨⟨(ψ d.1,ψ d.2),⟨⟨d,i,rfl⟩,hd'⟩,rfl⟩,he⟩
lemma jn {n:ℕ} (k:Fin n) (T:Tri (n+1)) :IsTriangulation n (bO (aO n k) T.1):=by
 set φ:=aO n k;have hm:cu φ:=dv n k;have hs:cz φ:=dS n k;refine⟨fun d hd=>(ar hd).2,?_,?_⟩
 . intro g2 d6 g1 e0 a6;obtain⟨e4,d0,rfl⟩:=an (ar d6).1;obtain⟨e3,d2,rfl⟩:=an (ar e0).1;have hlt:∀{a b:Fin (n+1)},φ a < φ b->a < b:=fun h=>by
    by_contra E;push Not at E;exact not_lt_of_ge (hm E) h
   apply T.2.2.1 e4 d0 e3 d2;rcases a6 with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
   . exact ab ⟨hlt h1,hlt h2,hlt h3⟩
   . exact ac ⟨hlt h1,hlt h2,hlt h3⟩
 . intro ⟨u,v⟩ a7 e5;have hmem:∀a b:Fin (n+1),φ a=u->φ b=v->(a,b)∉T.1:=by
    intro a b ha hb h;apply e5;exact bd ⟨aL ⟨(a,b),h,by simp[J,ha,hb]⟩,a7⟩
   have G:∀e∈T.1,Crosses (u,v) (φ e.1,φ e.2)->∃f∈bO φ T.1,Crosses (u,v) f:=by
    intro e H a6;have d4:IsDiag n (φ e.1,φ e.2):=by
     rcases a6 with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
     . have h1':=au.mp h1;have h2':=au.mp h2;have h3':=au.mp h3;exact⟨by omega,by omega⟩
     . have h1':=au.mp h1;have h2':=au.mp h2;have h3':=au.mp h3;have g3:=v.isLt;exact⟨by omega,by intro ⟨_,hl⟩;omega⟩
    exact⟨(φ e.1,φ e.2),bd ⟨aL ⟨e,H,rfl⟩,d4⟩,a6⟩
   have i:∀{x y:Fin (n+1)},x < y->(φ x < φ y\/(x.val=k.val/\y.val=k.val+1)):=by intro x y e6;simp only[au,φ,aR] at e6 ⊢;split_ifs<;>omega
   by_cases a5:u=k
   . have fc:k.val+2<=v.val:=by have:=a7.1;rw[a5] at this;exact this
     let b:Fin (n+1):=⟨v.val+1,by omega⟩
     let a0:Fin (n+1):=⟨k.val,by omega⟩
     let a1:Fin (n+1):=⟨k.val+1,by omega⟩
     have V:φ a0=u:=(by ext;rw[a5];simp[φ,aO,a0]);have b3:φ a1=u:=(by ext;rw[a5];simp[φ,aO,a1]);have B:φ b=v:=by ext;simp[φ,aO,b];split_ifs<;>omega
     have hd1:IsDiag (n+1) (a1,b):=⟨by simp[a1,b];omega,by simp[a1]⟩
     obtain⟨e,H,c0⟩:=T.2.2.2 (a1,b) hd1 (hmem a1 b b3 B);rcases c0 with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
     . apply G e H;left;have L:u < φ e.1:=by rw[←b3];rcases i h1 with h|⟨A,_⟩;exact h;simp[a1] at A
       have K:φ e.1 < v:=by rw[←B];rcases i h2 with h|⟨_,D⟩;exact h;simp[b] at D;omega
       have N:v < φ e.2:=by rw[←B];rcases i h3 with h|⟨A,_⟩;exact h;simp[b] at A;omega
       exact⟨L,K,N⟩
     . by_cases he1:e.1=a0
       . have d1:IsDiag (n+1) (a0,b):=by
          refine⟨by simp[a0,b];omega,?_⟩
          rintro⟨h0,hl⟩;apply a7.2;simp[a0,b] at h0 hl;exact⟨by rw[a5];exact h0,by omega⟩
         obtain⟨f,Z,b7⟩:=T.2.2.2 (a0,b) d1 (hmem a0 b V B);have b5:=T.2.2.1 e H f Z;rcases b7 with ⟨f1,f2,f3⟩|⟨f1,f2,f3⟩
         . have X:f.1≠a1:=by
            intro bz;apply b5;left;refine⟨?_,?_,?_⟩<;>simp only[au,he1,bz,a0,a1,b] at*<;>omega
           apply G f Z;left;have L:u < φ f.1:=by rw[←V];rcases i f1 with h|⟨_,D⟩;exact h;exact be (ad D) X
           have K:φ f.1 < v:=by rw[←B];rcases i f2 with h|⟨_,D⟩;exact h;simp[b] at D;omega
           have N:v < φ f.2:=by rw[←B];rcases i f3 with h|⟨A,_⟩;exact h;simp[b] at A;omega
           exact⟨L,K,N⟩
         . have Y:f.2≠a1:=by
            intro bz;apply b5;right;refine⟨?_,?_,?_⟩<;>simp only[au,he1,bz,a0,a1,b] at*<;>omega
           apply G f Z;right;have L:φ f.1 < u:=by rw[←V];rcases i f1 with h|⟨_,D⟩;exact h;simp[a0] at D
           have K:u < φ f.2:=by rw[←V];rcases i f2 with h|⟨_,D⟩;exact h;exact be (ad D) Y
           have N:φ f.2 < v:=by rw[←B];rcases i f3 with h|⟨_,D⟩;exact h;simp[b] at D;omega
           exact⟨L,K,N⟩
       . apply G e H;right;have d3:e.1 < a0:=by
          simp only[au,a0,a1] at h1 ⊢;have:e.1.val≠k.val:=fun hv=>he1 (ad hv);omega
         have L:φ e.1 < u:=by rw[←V];rcases i d3 with h|⟨_,D⟩;exact h;simp[a0] at D
         have K:u < φ e.2:=by rw[←b3];rcases i h2 with h|⟨A,_⟩;exact h;simp[a1] at A
         have N:φ e.2 < v:=by rw[←B];rcases i h3 with h|⟨_,D⟩;exact h;simp[b] at D;omega
         exact⟨L,K,N⟩
   . by_cases a4:v=k
     . have g0:u.val+2<=k.val:=by have:=a7.1;rw[a4] at this;exact this
       let a:Fin (n+1):=⟨u.val,by omega⟩
       let U:Fin (n+1):=⟨k.val,by omega⟩
       let b1:Fin (n+1):=⟨k.val+1,by omega⟩
       have C:φ a=u:=by ext;simp[φ,aO,a];split_ifs<;>omega
       have b4:φ U=v:=(by ext;rw[a4];simp[φ,aO,U]);have Q:φ b1=v:=(by ext;rw[a4];simp[φ,aO,b1]);have d1:IsDiag (n+1) (a,U):=⟨by simp[a,U];omega,by simp[U];omega⟩
       obtain⟨e,H,b7⟩:=T.2.2.2 (a,U) d1 (hmem a U C b4);rcases b7 with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
       . by_cases he2:e.2=b1
         . have hd1:IsDiag (n+1) (a,b1):=by
            refine⟨by simp[a,b1];omega,?_⟩
            rintro⟨h0,hl⟩;apply a7.2;simp[a,b1] at h0 hl;exact⟨h0,by rw[a4];omega⟩
           obtain⟨f,Z,c0⟩:=T.2.2.2 (a,b1) hd1 (hmem a b1 C Q);have b5:=T.2.2.1 e H f Z;rcases c0 with ⟨f1,f2,f3⟩|⟨f1,f2,f3⟩
           . have X:f.1≠U:=by
              intro bs;apply b5;left;refine⟨?_,?_,?_⟩<;>simp only[au,he2,bs,a,U,b1] at*<;>omega
             apply G f Z;left;have L:u < φ f.1:=by rw[←C];rcases i f1 with h|⟨A,_⟩;exact h;simp[a] at A;omega
             have K:φ f.1 < v:=by rw[←Q];rcases i f2 with h|⟨A,_⟩;exact h;exact be (ad A) X
             have N:v < φ f.2:=by rw[←Q];rcases i f3 with h|⟨A,_⟩;exact h;simp[b1] at A
             exact⟨L,K,N⟩
           . have Y:f.2≠U:=by
              intro bs;apply b5;right;refine⟨?_,?_,?_⟩<;>simp only[au,he2,bs,a,U,b1] at*<;>omega
             apply G f Z;right;have L:φ f.1 < u:=by rw[←C];rcases i f1 with h|⟨_,D⟩;exact h;simp[a] at D;omega
             have K:u < φ f.2:=by rw[←C];rcases i f2 with h|⟨A,_⟩;exact h;simp[a] at A;omega
             have N:φ f.2 < v:=by rw[←Q];rcases i f3 with h|⟨A,_⟩;exact h;exact be (ad A) Y
             exact⟨L,K,N⟩
         . apply G e H;left;have e2:b1 < e.2:=by
            simp only[au,U,b1] at h3 ⊢;have:e.2.val≠k.val+1:=fun hv=>he2 (ad hv);omega
           have L:u < φ e.1:=by rw[←C];rcases i h1 with h|⟨A,_⟩;exact h;simp[a] at A;omega
           have K:φ e.1 < v:=by rw[←b4];rcases i h2 with h|⟨_,D⟩;exact h;simp[U] at D
           have N:v < φ e.2:=by rw[←Q];rcases i e2 with h|⟨A,_⟩;exact h;simp[b1] at A
           exact⟨L,K,N⟩
       . apply G e H;right;have L:φ e.1 < u:=by rw[←C];rcases i h1 with h|⟨_,D⟩;exact h;simp[a] at D;omega
         have K:u < φ e.2:=by rw[←C];rcases i h2 with h|⟨A,_⟩;exact h;simp[a] at A;omega
         have N:φ e.2 < v:=by rw[←b4];rcases i h3 with h|⟨_,D⟩;exact h;simp[U] at D
         exact⟨L,K,N⟩
     . let a:Fin (n+1):=if h:u.val < k.val then ⟨u.val,by omega⟩ else ⟨u.val+1,by omega⟩
       let b:Fin (n+1):=if h:v.val < k.val then ⟨v.val,by omega⟩ else ⟨v.val+1,by omega⟩
       have C:φ a=u:=by ext;simp only[φ,aR,a];have:u.val≠k.val:=fun h=>a5 (ad h);split_ifs<;>dsimp at*<;>omega
       have B:φ b=v:=by ext;simp only[φ,aR,b];have:v.val≠k.val:=fun h=>a4 (ad h);split_ifs<;>dsimp at*<;>omega
       have hd:IsDiag (n+1) (a,b):=gP hm hs (by simpa[J,C,B] using a7);obtain⟨e,H,a6⟩:=T.2.2.2 (a,b) hd (hmem a b C B);have c3:∀x:Fin (n+1),φ x=u->x=a:=by intro x A;apply ad;have:u.val≠k.val:=fun h=>a5 (ad h);have b6:(φ x).val=u.val:=af Fin.val A;simp only[φ,aR] at b6;simp only[a];split_ifs at b6 ⊢<;>dsimp at*<;>omega
       have cs:∀x:Fin (n+1),φ x=v->x=b:=by intro x A;apply ad;have:v.val≠k.val:=fun h=>a4 (ad h);have b6:(φ x).val=v.val:=af Fin.val A;simp only[φ,aR] at b6;simp only[b];split_ifs at b6 ⊢<;>dsimp at*<;>omega
       have c2:∀x,a < x->u < φ x:=fun x h=>by
        have E:=hm h.le;rw[C] at E;exact lt_of_le_of_ne E (fun eq=>h.ne (c3 x eq.symm).symm)
       have e1:∀x,x < a->φ x < u:=fun x h=>by
        have E:=hm h.le;rw[C] at E;exact lt_of_le_of_ne E (fun eq=>h.ne (c3 x eq))
       have d5:∀x,b < x->v < φ x:=fun x h=>by
        have E:=hm h.le;rw[B] at E;exact lt_of_le_of_ne E (fun eq=>h.ne (cs x eq.symm).symm)
       have c1:∀x,x < b->φ x < v:=fun x h=>by
        have E:=hm h.le;rw[B] at E;exact lt_of_le_of_ne E (fun eq=>h.ne (cs x eq))
       rcases a6 with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
       . exact G e H (ab ⟨c2 _ h1,c1 _ h2,d5 _ h3⟩)
       . exact G e H (ac ⟨e1 _ h1,c2 _ h2,c1 _ h3⟩)
lemma jo {N n:ℕ} {φ:Fin N->Fin n} (A:cu φ) (K:cz φ) (T:Tri N) :IsTriangulation n (bO φ T.1):=by
 have a4:n<=N:=by
  have:=Fintype.card_le_of_surjective φ K
  simpa using this
 obtain⟨d,rfl⟩:=ex a4;induction d with
 | zero=>
  have H:Function.Bijective φ:=(Finite.injective_iff_surjective).mpr K |> fun hi=>⟨hi,K⟩;have a7:∀x:Fin n,φ x=x:=by
   have Y:∀i:ℕ,(hi:i < n)->i<=(φ ⟨i,hi⟩).val:=by
    intro i;induction i with
    | zero=>intro _;omega
    | succ i G=>
     intro hi;have h1:=G (by omega);have hlt:φ ⟨i,by omega⟩ < φ ⟨i+1,hi⟩:=lt_of_le_of_ne (A (by simp[bb])) (fun eq=>by
       have:=H.1 eq;simp[Fin.ext_iff] at this)
     simp only[au] at hlt;omega
   have hle':∀i:ℕ,(hi:i < n)->(φ ⟨i,hi⟩).val<=i:=by
    intro i hi;have X:∀j:ℕ,(hj:j < n)->(n-1-j)>=(φ ⟨n-1-j,by omega⟩).val:=by
     intro j;induction j with
     | zero=>intro _;have:=(φ ⟨n-1,by omega⟩).isLt;omega
     | succ j G=>
      intro hj;have h1:=G (by omega);have hlt:φ ⟨n-1-(j+1),by omega⟩ < φ ⟨n-1-j,by omega⟩:=lt_of_le_of_ne (A (by simp[bb];omega)) (fun eq=>by
        have:=H.1 eq;simp[Fin.ext_iff] at this;omega)
      simp only[au] at hlt;omega
    have:=X (n-1-i) (by omega)
    have Q:n-1-(n-1-i)=i:=(by omega);simpa[Q] using this
   intro x;exact ad (cZ (hle' x.val x.isLt) (Y x.val x.isLt))
  have b0:bO φ T.1=T.1:=by
   ext e;simp only[bO,bD,bc,J,a7];constructor
   . rintro⟨⟨d,hd,rfl⟩,_⟩;exact hd
   . intro he;exact⟨⟨e,he,rfl⟩,T.2.1 e he⟩
  simpa[b0] using T.2
 | succ d G=>
  have D:¬Function.Injective φ:=by
   intro V
   have:=Fintype.card_le_of_injective φ V
   simp at this
  have a6:∃k:Fin (n+d),φ ⟨k.val,by omega⟩=φ ⟨k.val+1,by omega⟩:=by
   by_contra hall;push Not at hall;apply D;intro a b C;by_contra a5;rcases lt_or_gt_of_ne a5 with hlt|hgt
   . have h1:=A (show ⟨a.val,a.isLt⟩<=(⟨a.val+1,by omega⟩:Fin (n+d+1)) by simp[bb])
     have h2:=A (show (⟨a.val+1,by omega⟩:Fin (n+d+1))<=b by simp[bb];exact hlt)
     rw[←C] at h2;exact hall ⟨a.val,by omega⟩ (cZ h1 h2)
   . have h1:=A (show ⟨b.val,b.isLt⟩<=(⟨b.val+1,by omega⟩:Fin (n+d+1)) by simp[bb])
     have h2:=A (show (⟨b.val+1,by omega⟩:Fin (n+d+1))<=a by simp[bb];exact hgt)
     rw[C] at h2;exact hall ⟨b.val,by omega⟩ (cZ h1 h2)
  obtain⟨k,hk⟩:=a6;let φ':Fin (n+d)->Fin n:=fun i=>
   if h:i.val<=k.val then φ ⟨i.val,by omega⟩ else φ ⟨i.val+1,by omega⟩
  have E:φ=φ'∘aO (n+d) k:=by
   funext i
   dsimp[φ',Function.comp_apply];by_cases hi:i.val<=k.val
   . have B:(aO (n+d) k i).val=i.val:=by simp[aR,hi]
     rw[ao (by omega)];congr 1;ext;exact B.symm
   . by_cases Z:i.val=k.val+1
     . have B:(aO (n+d) k i).val=k.val:=by simp[aR,hi];omega
       rw[ao (by omega)];have h1:(⟨(aO (n+d) k i).val,by omega⟩:Fin (n+d+1))=⟨k.val,by omega⟩:=by ext;exact B
       have h2:i=⟨k.val+1,by omega⟩:=by ext;exact Z
       rw[h1];exact (af φ h2).trans hk.symm
     . have B:(aO (n+d) k i).val=i.val-1:=by simp[aR,hi]
       rw[aj (by omega)];congr 1;ext;simp only[B];omega
  have hm':cu φ':=by
   intro a b C;have U:a.val<=b.val:=bb.mp C;dsimp[φ'];split_ifs with ha hb hb
   . exact A (bb.mpr (by dsimp;exact U))
   . exact A (bb.mpr (by dsimp;omega))
   . omega
   . exact A (bb.mpr (by dsimp;omega))
  have hs':cz φ':=by intro y;obtain⟨x,hx⟩:=K y;refine⟨aO (n+d) k x,?_⟩;simpa[E] using hx
  let T':Tri (n+d):=⟨bO (aO (n+d) k) T.1,jn k T⟩;have L:=gQ (φ:=φ') (ψ:=aO (n+d) k) hm' hs' T.1;rw[E,←L];exact G hm' hs' T' (by omega)
def push {N n:ℕ} (φ:Fin N->Fin n) (hm:cu φ) (hs:cz φ) (T:Tri N):Tri n:=⟨bO φ T.1,jo hm hs T⟩
lemma cV {n:ℕ} (hn:3<=n) (T:Tri n):T.1.card=n-3:=by
 obtain⟨m,rfl⟩:=ex hn;induction m with
 | zero=>
  have L:T.1=∅:=by
   ext d;simp only[bE,iff_false];intro hd;have h:=T.2.1 d hd;have h1:=d.1.isLt;have h2:=d.2.isLt
   have:=h.1;have:=h.2;omega
  simp[L]
 | succ m ih=>
  obtain⟨w,b3,b4,_,_,E⟩:=fT T (u:=⟨0,by omega⟩) (v:=⟨3+m,by omega⟩) (by simp;omega) (ac (by simp)) (by
        intro d _ b0;rcases b0 with ⟨_,_,h3⟩|⟨h1,_,_⟩
        . have h3':=au.mp h3;simp only at h3';have:=d.2.isLt;omega
        . have h1':=au.mp h1;simp at h1')
  have H:=eT b3 b4 E;let k:Fin (3+m):=⟨w.val-1,by omega⟩
  let φ:=aO (3+m) k;let T':Tri (3+m):=push φ (dv _ k) (dS _ k) T;let i:Fin (3+m+1)×Fin (3+m+1):=(⟨w.val-1,by omega⟩,⟨w.val+1,by omega⟩)
  have K:T'.1=(T.1.erase i).image (J φ):=by
   ext e;simp only[T',push,bO,bD,bc,cr];constructor
   . rintro⟨⟨d,A,rfl⟩,U⟩;refine⟨d,⟨?_,A⟩,rfl⟩;intro G;subst G;have h1:(J φ i).1.val=w.val-1:=by simp only[J,φ,aR,k,i];split_ifs<;>omega
     have h2:(J φ i).2.val=w.val:=by simp only[J,φ,aR,k,i];split_ifs<;>omega
     have:=U.1;omega
   . rintro⟨d,⟨Z,A⟩,rfl⟩;refine⟨⟨d,A,rfl⟩,?_⟩;have V:=T.2.1 d A;have a4:=V.1;have X:=H d A;have bz:d.1.val≠w.val:=fun h=>X.1 (ad h);have c1:d.2.val≠w.val:=fun h=>X.2 (ad h);have a7:(φ d.1).val+2<=(φ d.2).val:=by
      simp only[φ,aR,k];split_ifs with h1 h2 h2
      . exact a4
      . have bs:d.2.val-d.1.val≠2\/d.1.val≠w.val-1:=by
         by_contra hc;push Not at hc;apply Z;ext<;>simp[i]<;>omega
        omega
      . omega
      . omega
     refine⟨a7,?_⟩
     rintro⟨h0,hl⟩;apply V.2;simp only[J,φ,aR,k] at h0 hl;split_ifs at h0 hl<;>omega
  have a5:Set.InjOn (J φ) ↑(T.1.erase i):=by
   intro C N D Q G;have h1:=H C (dp N);have h2:=H D (dp Q);have B:∀x y:Fin (3+m+1),x≠w->y≠w->φ x=φ y->x=y:=by intro x y hx hy b5;apply ad;have Y:(φ x).val=(φ y).val:=af Fin.val b5;have cs:x.val≠w.val:=fun h=>hx (ad h);have c3:y.val≠w.val:=fun h=>hy (ad h);simp only[φ,aR,k] at Y;split_ifs at Y<;>omega
   have b7:φ C.1=φ D.1:=af Prod.fst G;have b6:φ C.2=φ D.2:=af Prod.snd G;exact al (B _ _ h1.1 h2.1 b7) (B _ _ h1.2 h2.2 b6)
  have a6:T'.1.card=T.1.card-1:=by rw[K,card_image_of_injOn a5,card_erase_of_mem E]
  have c2:=ih (by omega) T';have c0:1<=T.1.card:=one_le_card.mpr ⟨i,E⟩;omega
lemma fU {n:ℕ} (e:3<=n) (T U:Tri n) :(T.1 \ U.1).card=(U.1 \ T.1).card:=by have h1:=cV e T;have h2:=cV e U;have hs1:(T.1 \ U.1).card+(T.1∩U.1).card=T.1.card:=card_sdiff_add_card_inter T.1 U.1;have hs2:(U.1 \ T.1).card+(U.1∩T.1).card=U.1.card:=card_sdiff_add_card_inter U.1 T.1;rw[inter_comm] at hs2;omega
lemma dw {n:ℕ} (i:3<=n) {T U:Tri n} :(assoc n).Adj T U↔(T.1 \ U.1).card=1:=by
 unfold assoc;rw[SimpleGraph.fromRel_adj];constructor
 . rintro⟨_,h|h⟩
   . exact h
   . rwa[fU i T U]
 . intro h;refine⟨?_,ab h⟩;intro e;subst e;simp at h
lemma eC {n:ℕ} (E:3<=n) {T U:Tri n} (hadj:(assoc n).Adj T U) :∃d d':aK n,T.1 \ U.1={d}/\U.1 \ T.1={d'}/\Crosses d d':=by
 have h1:(T.1 \ U.1).card=1:=(dw E).mp hadj;have h2:(U.1 \ T.1).card=1:=by rw[←fU E T U];exact h1
 obtain⟨d,K⟩:=card_eq_one.mp h1;obtain⟨d',hd'⟩:=card_eq_one.mp h2;refine⟨d,d',K,hd',?_⟩;have A:d∈T.1 \ U.1:=by rw[K];exact ct d
 have B:d∈T.1:=(cq A).1;have H:d∉U.1:=(cq A).2;obtain⟨e,G,C⟩:=U.2.2.2 d (T.2.1 d B) H;have D:e∉T.1:=fun h=>T.2.2.1 d B e h C;have i:e∈U.1 \ T.1:=dl ⟨G,D⟩;rw[hd',bo] at i;rwa[←i]
lemma eh {N n:ℕ} (hn:3<=n) (φ:Fin N->Fin n) (A:cu φ) (i:cz φ) {T U:Tri N} (hadj:(assoc N).Adj T U) :push φ A i T=push φ A i U\/((assoc n).Adj (push φ A i T) (push φ A i U)/\∃d d':aK N,T.1 \ U.1={d}/\U.1 \ T.1={d'}/\Crosses (J φ d) (J φ d')):=by
 have hN:3<=N:=le_trans hn (by simpa using Fintype.card_le_of_surjective φ i);obtain⟨d,d',hd,hd',_⟩:=eC hN hadj;have X:(push φ A i T).1 \ (push φ A i U).1⊆{J φ d}:=by
  intro e he;obtain⟨a5,a7⟩:=cq he;obtain⟨D,L⟩:=ar a5;obtain⟨x,Q,rfl⟩:=an D;have V:x∉U.1:=fun h=>
   a7 (bd ⟨aL ⟨x,h,rfl⟩,L⟩)
  have B:x∈T.1 \ U.1:=dl ⟨Q,V⟩;rw[hd,bo] at B;subst B;exact ct _
 have Z:((push φ A i T).1 \ (push φ A i U).1).card<=1:=by exact (card_le_card X).trans (by simp)
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp Z with h0|h1
 . left;have H:(push φ A i T).1⊆(push φ A i U).1:=sdiff_eq_empty_iff_subset.mp (dh.mp h0);exact aV H
 . right;have hadj':(assoc n).Adj (push φ A i T) (push φ A i U):=(dw hn).mpr h1;refine⟨hadj',d,d',hd,hd',?_⟩;obtain⟨e,e',he,he',b0⟩:=eC hn hadj';have hsub':(push φ A i U).1 \ (push φ A i T).1⊆{J φ d'}:=by
    intro x hx;obtain⟨V,Q⟩:=cq hx;obtain⟨K,G⟩:=ar V;obtain⟨y,a4,rfl⟩:=an K;have a6:y∉T.1:=fun h=>
     Q (bd ⟨aL ⟨y,h,rfl⟩,G⟩)
    have C:y∈U.1 \ T.1:=dl ⟨a4,a6⟩;rw[hd',bo] at C;subst C;exact ct _
   have Y:e=J φ d:=(by have:e∈({J φ d}:bf _):=X (by rw[he];exact ct e);exact bo.mp this);have E:e'=J φ d':=(by have:e'∈({J φ d'}:bf _):=hsub' (by rw[he'];exact ct e');exact bo.mp this);rwa[←Y,←E]
lemma jp {N B A:ℕ} (i:Tri N->Tri B) (e:Tri N->Tri A) (K:∀{T U:Tri N},(assoc N).Adj T U->(i T=i U/\(e T=e U\/(assoc A).Adj (e T) (e U)))\/((assoc B).Adj (i T) (i U)/\e T=e U)) :∀{T U:Tri N} (w:(assoc N).Walk T U),(assoc B).Reachable (i T) (i U)/\(assoc A).Reachable (e T) (e U)/\(assoc B).dist (i T) (i U)+(assoc A).dist (e T) (e U)<=w.length:=by
 intro T U w;induction w with
 | nil=>exact⟨.refl _,.refl _,by simp⟩
 | @cons a b c hadj w V=>
  obtain⟨D,E,hd⟩:=V;rcases K hadj with ⟨H,C|hadj2⟩|⟨G,C⟩
  . rw[H,C];exact⟨D,E,by simp;omega⟩
  . rw[H];have hr2':(assoc A).Reachable (e a) (e c):=(SimpleGraph.Adj.reachable hadj2).trans E;obtain⟨X,L⟩:=E.exists_walk_length_eq_dist;have Z:(assoc A).dist (e a) (e c)<=(assoc A).dist (e b) (e c)+1:=by
     have:=(assoc A).dist_le (dB hadj2 X)
     simp only[dm,L] at this;exact this
    exact⟨D,hr2',by simp;omega⟩
  . rw[C];have hr1':(assoc B).Reachable (i a) (i c):=(SimpleGraph.Adj.reachable G).trans D;obtain⟨Y,Q⟩:=D.exists_walk_length_eq_dist;have hd1:(assoc B).dist (i a) (i c)<=(assoc B).dist (i b) (i c)+1:=by
     have:=(assoc B).dist_le (dB G Y)
     simp only[dm,Q] at this;exact this
    exact⟨hr1',E,by simp;omega⟩
lemma eo {N n:ℕ} (f:Tri N->Tri n) (e:∀{T U:Tri N},(assoc N).Adj T U->f T=f U\/(assoc n).Adj (f T) (f U)) :∀{T U:Tri N} (w:(assoc N).Walk T U),(assoc n).Reachable (f T) (f U)/\(assoc n).dist (f T) (f U)<=w.length:=by
 intro T U w;induction w with
 | nil=>exact⟨.refl _,by simp⟩
 | @cons a b c hadj w A=>
  obtain⟨hr,C⟩:=A;rcases e hadj with i|hadj'
  . rw[i];exact⟨hr,by simp;omega⟩
  . have hr':(assoc n).Reachable (f a) (f c):=(SimpleGraph.Adj.reachable hadj').trans hr;obtain⟨p,B⟩:=hr.exists_walk_length_eq_dist;have hd':(assoc n).dist (f a) (f c)<=(assoc n).dist (f b) (f c)+1:=by
     have:=(assoc n).dist_le (dB hadj' p)
     simp only[dm,B] at this;exact this
    exact⟨hr',by simp;omega⟩
lemma jq {N D C B:ℕ} (i:Tri N->Tri D) (A:Tri N->Tri C) (e:Tri N->Tri B) (V:∀{T U:Tri N},(assoc N).Adj T U->(i T=i U/\A T=A U/\(e T=e U\/(assoc B).Adj (e T) (e U)))\/(i T=i U/\(assoc C).Adj (A T) (A U)/\e T=e U)\/((assoc D).Adj (i T) (i U)/\A T=A U/\e T=e U)) :∀{T U:Tri N} (w:(assoc N).Walk T U),(assoc D).Reachable (i T) (i U)/\(assoc C).Reachable (A T) (A U)/\(assoc B).Reachable (e T) (e U)/\(assoc D).dist (i T) (i U)+(assoc C).dist (A T) (A U)+(assoc B).dist (e T) (e U)<=w.length:=by
 intro T U w;induction w with
 | nil=>exact⟨.refl _,.refl _,.refl _,by simp⟩
 | @cons a b c hadj w ih=>
  obtain⟨G,H,E,hd⟩:=ih;rcases V hadj with ⟨L,Q,K|a3⟩|⟨L,a2,K⟩|⟨a1,Q,K⟩
  . rw[L,Q,K];exact⟨G,H,E,by simp;omega⟩
  . rw[L,Q];obtain⟨p3,X⟩:=E.exists_walk_length_eq_dist;have a5:(assoc B).dist (e a) (e c)<=(assoc B).dist (e b) (e c)+1:=by
     have:=(assoc B).dist_le (dB a3 p3)
     simp only[dm,X] at this;exact this
    exact⟨G,H,(SimpleGraph.Adj.reachable a3).trans E,by simp;omega⟩
  . rw[L,K];obtain⟨p2,Z⟩:=H.exists_walk_length_eq_dist;have a4:(assoc C).dist (A a) (A c)<=(assoc C).dist (A b) (A c)+1:=by
     have:=(assoc C).dist_le (dB a2 p2)
     simp only[dm,Z] at this;exact this
    exact⟨G,(SimpleGraph.Adj.reachable a2).trans H,E,by simp;omega⟩
  . rw[Q,K];obtain⟨p1,Y⟩:=G.exists_walk_length_eq_dist;have hd1:(assoc D).dist (i a) (i c)<=(assoc D).dist (i b) (i c)+1:=by
     have:=(assoc D).dist_le (dB a1 p1)
     simp only[dm,Y] at this;exact this
    exact⟨(SimpleGraph.Adj.reachable a1).trans G,H,E,by simp;omega⟩
lemma fV {N n:ℕ} (B:3<=n) (φ:Fin N->Fin n) (e:cu φ) (i:cz φ) {T U:Tri N} (hr:(assoc N).Reachable T U) :(assoc n).Reachable (push φ e i T) (push φ e i U)/\(assoc n).dist (push φ e i T) (push φ e i U)<=(assoc N).dist T U:=by
 obtain⟨w,C⟩:=hr.exists_walk_length_eq_dist;have h:=eo (push φ e i) (fun hadj=>by
  rcases eh B φ e i hadj with A|⟨ha,_⟩
  . exact ab A
  . exact ac ha) w
 simpa[C] using h
def bu {n:ℕ} (a b:Fin n):aK n:=if a<=b then (a,b) else (b,a)
def ak {n:ℕ} (k:ℕ) (i:Fin n):Fin n:=⟨(i.val+k)%n,Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
def aA {n:ℕ} (k:ℕ) (d:aK n):aK n:=bu (ak k d.1) (ak k d.2)
lemma gR {n:ℕ} (e A:ℕ) (i:Fin n) :ak e (ak A i)=ak (A+e) i:=by ext;simp[ak,Nat.add_assoc]
lemma jr {n:ℕ} (i:Fin n):ak 0 i=i:=by ext;simp[ak,aW i.isLt]
lemma jt {n:ℕ} (i:Fin n):ak n i=i:=by ext;simp[ak,aW i.isLt]
lemma fW {n k:ℕ} (e:n≠0) :(k+(n-k%n)%n)%n=0:=by
 have hlt:k%n < n:=Nat.mod_lt k (Nat.pos_of_ne_zero e);rw[Nat.add_mod,Nat.mod_mod];by_cases h0:k%n=0
 . simp[h0]
 . rw[aW (by omega:n-k%n < n),show k%n+(n-k%n)=n by omega,
    Nat.mod_self]
lemma ju {n:ℕ} {d:aK n} (D:IsDiag n d) :IsDiag n (aA 1 d):=by
 have h1:=D.1;have h2:=D.2;have E:=d.1.isLt;have G:=d.2.isLt;have A:0 < n:=by omega
 unfold aA bu ak;by_cases hb:d.2.val+1=n
 . have ha:1<=d.1.val:=by omega
   have e:(d.1.val+1)%n=d.1.val+1:=aW (by omega);have i:(d.2.val+1)%n=0:=(by rw[hb,Nat.mod_self]);have B:¬(⟨(d.1.val+1)%n,Nat.mod_lt _ A⟩:Fin n)<=⟨(d.2.val+1)%n,Nat.mod_lt _ A⟩:=(by simp only[bb,e,i];omega);rw[aj B];refine⟨?_,?_⟩
   . dsimp;rw[e,i];omega
   . rintro⟨_,hl⟩;dsimp at hl;rw[e] at hl;omega
 . have e:(d.1.val+1)%n=d.1.val+1:=aW (by omega);have i:(d.2.val+1)%n=d.2.val+1:=aW (by omega);have C:(⟨(d.1.val+1)%n,Nat.mod_lt _ A⟩:Fin n)<=⟨(d.2.val+1)%n,Nat.mod_lt _ A⟩:=(by simp only[bb,e,i];omega);rw[ao C];refine⟨?_,?_⟩
   . dsimp;rw[e,i];omega
   . rintro⟨h0,_⟩;dsimp at h0;rw[e] at h0;omega
lemma jv {n:ℕ} {d e:aK n} (D:IsDiag n d) (he:IsDiag n e) :Crosses (aA 1 d) (aA 1 e)↔Crosses d e:=by
 have h1:=D.1;have h2:=D.2;have h3:=he.1;have L:=he.2;have G:=d.1.isLt;have E:=d.2.isLt;have H:=e.1.isLt;have K:=e.2.isLt;unfold aA bu ak;by_cases C:d.2.val+1=n<;>by_cases B:e.2.val+1=n
 . have i:(d.1.val+1)%n=d.1.val+1:=aW (by omega);have A:(d.2.val+1)%n=0:=(by rw[C,Nat.mod_self]);have hs1:(e.1.val+1)%n=e.1.val+1:=aW (by omega);have hs2:(e.2.val+1)%n=0:=(by rw[B,Nat.mod_self]);simp only[Crosses,au,bb,i,A,hs1,hs2];split_ifs<;>dsimp<;>omega
 . have i:(d.1.val+1)%n=d.1.val+1:=aW (by omega);have A:(d.2.val+1)%n=0:=(by rw[C,Nat.mod_self]);have hs1:(e.1.val+1)%n=e.1.val+1:=aW (by omega);have hs2:(e.2.val+1)%n=e.2.val+1:=aW (by omega);simp only[Crosses,au,bb,i,A,hs1,hs2];split_ifs<;>dsimp<;>omega
 . have i:(d.1.val+1)%n=d.1.val+1:=aW (by omega);have A:(d.2.val+1)%n=d.2.val+1:=aW (by omega);have hs1:(e.1.val+1)%n=e.1.val+1:=aW (by omega);have hs2:(e.2.val+1)%n=0:=(by rw[B,Nat.mod_self]);simp only[Crosses,au,bb,i,A,hs1,hs2];split_ifs<;>dsimp<;>omega
 . have i:(d.1.val+1)%n=d.1.val+1:=aW (by omega);have A:(d.2.val+1)%n=d.2.val+1:=aW (by omega);have hs1:(e.1.val+1)%n=e.1.val+1:=aW (by omega);have hs2:(e.2.val+1)%n=e.2.val+1:=aW (by omega);simp only[Crosses,au,bb,i,A,hs1,hs2];split_ifs<;>dsimp<;>omega
lemma dx {n:ℕ} (i e:ℕ) {d:aK n} :aA i (aA e d)=aA (e+i) d:=by
 unfold aA bu;by_cases h:ak e d.1<=ak e d.2
 . simp only[h,↓reduceIte,gR]
 . simp only[h,↓reduceIte,gR];by_cases h1:ak (e+i) d.2<=ak (e+i) d.1<;>
   by_cases h2:ak (e+i) d.1<=ak (e+i) d.2
   . have A:=cZ h1 h2;simp[A]
   . simp[h1,h2]
   . simp[h1,h2]
   . exact be (le_total (ak (e+i) d.2) (ak (e+i) d.1)) (by tauto)
lemma eU {n:ℕ} {d:aK n} (h:d.1<=d.2):aA 0 d=d:=by unfold aA bu;simp[jr,h]
lemma eV {n:ℕ} (k:ℕ) {d:aK n} (i:IsDiag n d) :IsDiag n (aA k d):=by
 induction k with
 | zero=>rwa[eU (b8 i).le]
 | succ k e=>rw[show k+1=k+1 from rfl,←dx 1 k];exact ju e
lemma gS {n:ℕ} (k:ℕ) {d e:aK n} (i:IsDiag n d) (he:IsDiag n e) :Crosses (aA k d) (aA k e)↔Crosses d e:=by
 induction k with
 | zero=>rw[eU (b8 i).le,eU (b8 he).le]
 | succ k A=>rw[←dx 1 k,←dx 1 k,jv (eV k i) (eV k he),A]
lemma fX {n:ℕ} {d:aK n} (h:d.1<=d.2):aA n d=d:=by unfold aA bu;simp[jt,h]
def az {n:ℕ} (k:ℕ) (T:Tri n):Tri n:=⟨T.1.image (aA k),by
  refine⟨?_,?_,?_⟩
  . intro e he;obtain⟨d,hd,rfl⟩:=an he;exact eV k (T.2.1 d hd)
  . intro e₁ he₁ e₂ he₂;obtain⟨d₁,hd₁,rfl⟩:=an he₁;obtain⟨d₂,hd₂,rfl⟩:=an he₂;rw[gS k (T.2.1 d₁ hd₁) (T.2.1 d₂ hd₂)];exact T.2.2.1 d₁ hd₁ d₂ hd₂
  . intro e he hnot;by_cases hn0:n=0
    . subst hn0;exact Fin.elim0 e.1
    . let k':=(n-k%n)%n;have hk:(k'+k)%n=0:=(by rw[Nat.add_comm];exact fW hn0);have i:∀d:aK n,d.1<=d.2->aA k (aA k' d)=d:=by
       intro d G;rw[dx];have D:∀x:Fin n,ak (k'+k) x=x:=(by intro x;ext;dsimp[ak];rw[Nat.add_mod,hk,Nat.add_zero,Nat.mod_mod,aW x.isLt]);unfold aA bu;simp[D,G]
      let B:=aA k' e;have he0:IsDiag n B:=eV k' he;have A:B∉T.1:=fun h=>
       hnot (aL ⟨B,h,i e (b8 he).le⟩)
      obtain⟨d,C,E⟩:=T.2.2.2 B he0 A;refine⟨aA k d,aL ⟨d,C,rfl⟩,?_⟩;rw[←i e (b8 he).le,gS k he0 (T.2.1 d C)];exact E⟩
lemma fY {n:ℕ} (A i:ℕ) (T:Tri n) :az A (az i T)=az (i+A) T:=by
 apply cN;ext e;simp only[az,bc];constructor
 . rintro⟨d',⟨d,B,rfl⟩,rfl⟩;exact⟨d,B,(dx A i).symm⟩
 . rintro⟨d,B,rfl⟩;exact⟨aA i d,⟨d,B,rfl⟩,dx A i⟩
lemma fZ {n:ℕ} (T:Tri n):az 0 T=T:=by
 apply cN;ext e;simp only[az,bc];constructor
 . rintro⟨d,i,rfl⟩;rwa[eU (b8 (T.2.1 d i)).le]
 . intro he;exact⟨e,he,eU (b8 (T.2.1 e he)).le⟩
lemma f0 {n:ℕ} (k:ℕ) (T:Tri n):az (k%n) T=az k T:=by
 apply cN;ext e;have hv:∀x:Fin n,ak (k%n) x=ak k x:=fun x=>by
  ext;simp[ak,Nat.add_mod]
 have i:∀d:aK n,aA (k%n) d=aA k d:=fun d=>by
  simp[aA,hv]
 simp[az,i]
def dZ (n k:ℕ):(assoc n) ≃g (assoc n):=if hn0:n=0 then
  {toFun:=id,invFun:=id,left_inv:=fun _=>rfl,right_inv:=fun _=>rfl,
   map_rel_iff':=Iff.rfl}
 else
  let k':=(n-k%n)%n
  have hk1:(k+k')%n=0:=fW hn0
  have hk2:(k'+k)%n=0:=by rwa[Nat.add_comm]
  have A:∀T:Tri n,az k' (az k T)=T:=fun T=>by
   rw[fY,←f0,hk1,fZ]
  have N:∀T:Tri n,az k (az k' T)=T:=fun T=>by
   rw[fY,←f0,hk2,fZ]
  have i:∀(m:ℕ) (T U:Tri n),((az m T).1 \ (az m U).1).card=(T.1 \ U.1).card:=by
   intro m T U;have G:∀a b:aK n,IsDiag n a->IsDiag n b->aA m a=aA m b->a=b:=by
    intro a b ha hb E;let m':=(n-m%n)%n;have X:(m+m')%n=0:=fW hn0;have C:∀d:aK n,d.1<=d.2->aA m' (aA m d)=d:=fun d V=>by
     rw[dx];have hv:∀x:Fin n,ak (m+m') x=x:=fun x=>by
      ext;dsimp[ak];rw[Nat.add_mod,X,Nat.add_zero,Nat.mod_mod,aW x.isLt]
     unfold aA bu;simp[hv,V]
    calc a=aA m' (aA m a):=(C a (b8 ha).le).symm
      _=aA m' (aA m b):=by rw[E]
      _=b:=C b (b8 hb).le
   have B:(az m T).1 \ (az m U).1=(T.1 \ U.1).image (aA m):=by
    ext e;simp only[az,mem_sdiff,bc];constructor
    . rintro⟨⟨d,D,rfl⟩,Q⟩;exact⟨d,⟨D,fun L=>Q ⟨d,L,rfl⟩⟩,rfl⟩
    . rintro⟨d,⟨D,L⟩,rfl⟩;refine⟨⟨d,D,rfl⟩,?_⟩;rintro⟨d',K,heq'⟩;have:=G d' d (U.2.1 d' K) (T.2.1 d D) heq';exact L (this▸K)
   rw[B,card_image_of_injOn];intro a ha b hb E;exact G a b (T.2.1 a (cq ha).1) (T.2.1 b (cq hb).1) E
  {toFun:=az k
   invFun:=az k'
   left_inv:=A
   right_inv:=N
   map_rel_iff':=by
    intro T U
    change (assoc n).Adj (az k T) (az k U)↔(assoc n).Adj T U
    unfold assoc
    simp only[SimpleGraph.fromRel_adj,i]
    constructor
    . rintro⟨H,h⟩;exact⟨fun B=>H (af (az k) B),h⟩
    . rintro⟨H,h⟩
      exact⟨fun B=>H (by have:=af (az k') B;rwa[A,A] at this),h⟩}
lemma f4 {n k:ℕ} (T U:Tri n) :(assoc n).dist (dZ n k T) (dZ n k U)=(assoc n).dist T U:=by
 let f:=dZ n k;have e:∀(g:(assoc n) ≃g (assoc n)) (X Y:Tri n),(assoc n).Reachable X Y->(assoc n).dist (g X) (g Y)<=(assoc n).dist X Y:=by intro g X Y h;obtain⟨w,i⟩:=h.exists_walk_length_eq_dist;simpa[i] using (assoc n).dist_le (w.map g.toHom)
 by_cases hr:(assoc n).Reachable T U
 . have hr':(assoc n).Reachable (f T) (f U):=hr.map f.toHom;apply cZ (e f T U hr);simpa using e f.symm (f T) (f U) hr'
 . have hr':¬(assoc n).Reachable (f T) (f U):=fun h=>
    hr (by simpa using h.map f.symm.toHom)
   rw[SimpleGraph.dist_eq_zero_of_not_reachable hr,SimpleGraph.dist_eq_zero_of_not_reachable hr']
def cn (n:ℕ) (k:Fin n) (i:Fin n):Fin (n+1):=if i.val<=k.val then ⟨i.val,by omega⟩ else ⟨i.val+1,by omega⟩
lemma dD (n:ℕ) (k i:Fin n) :(cn n k i).val=if i.val<=k.val then i.val else i.val+1:=by unfold cn;split_ifs<;>rfl
lemma f5 (n:ℕ) (k:Fin n):StrictMono (cn n k):=by intro a b e;simp only[au,dD] at e ⊢;split_ifs<;>omega
lemma gT (n:ℕ) (k i:Fin n) :aO n k (cn n k i)=i:=by ext;simp only[aR,dD];split_ifs<;>omega
lemma jw {n:ℕ} (k:Fin n) (i:k.val+1 < n) {d:aK n} (e:IsDiag n d):IsDiag (n+1) (J (cn n k) d):=by
 have h1:=e.1;have h2:=e.2;refine⟨?_,?_⟩
 . simp only[J,dD];split_ifs<;>omega
 . rintro⟨h0,hl⟩;apply h2;simp only[J,dD] at h0 hl;split_ifs at h0 hl<;>omega
lemma gU {n:ℕ} (k:Fin n) {d e:aK n} :Crosses (J (cn n k) d) (J (cn n k) e)↔Crosses d e:=by have i:=f5 n k;simp only[Crosses,J,i.lt_iff_lt]
def cO {n:ℕ} (hn:3<=n) (k:Fin n) (hk:k.val+1 < n) (T:Tri n):Tri (n+1):=
 let earD:Fin (n+1)×Fin (n+1):=(⟨k.val,by omega⟩,⟨k.val+2,by omega⟩)
 ⟨insert earD (T.1.image (J (cn n k))),by
  have hear_diag:IsDiag (n+1) earD:=by
   refine⟨by simp[earD],?_⟩
   rintro⟨h0,hl⟩;simp only[earD] at h0 hl;omega
  have i:∀d∈T.1,¬Crosses earD (J (cn n k) d):=by
   intro d _ K;rcases K with ⟨h1,h2,_⟩|⟨_,h2,h3⟩
   . simp only[earD,J,au,dD] at h1 h2;split_ifs at h1 h2<;>omega
   . simp only[earD,J,au,dD] at h2 h3;split_ifs at h2 h3<;>omega
  refine⟨?_,?_,?_⟩
  . intro d U;rcases aQ.mp U with rfl|him
    . exact hear_diag
    . obtain⟨e,N,rfl⟩:=an him;exact jw k hk (T.2.1 e N)
  . intro a5 V a6 X;rcases aQ.mp V with rfl|him1<;>
    rcases aQ.mp X with rfl|him2
    . exact eS _
    . obtain⟨E,C,rfl⟩:=an him2;exact i E C
    . obtain⟨D,B,rfl⟩:=an him1;exact fun h=>i D B (eB h)
    . obtain⟨D,B,rfl⟩:=an him1;obtain⟨E,C,rfl⟩:=an him2;rw[gU];exact T.2.2.1 D B E C
  . intro d U L;by_cases Q:d.1.val=k.val+1\/d.2.val=k.val+1
    . refine⟨earD,cl _ _,?_⟩;have hd1:=U.1;rcases Q with h1|h2
      . right;refine⟨?_,?_,?_⟩<;>simp only[earD,au]<;>omega
      . left;refine⟨?_,?_,?_⟩<;>simp only[earD,au]<;>omega
    . push Not at Q;let d':=J (aO n k) d;have A:J (cn n k) d'=d:=by ext<;>simp only[J,d',dD,aR]<;>split_ifs<;>omega
      have G:IsDiag n d':=by
       have hd1:=U.1;have Y:=U.2;refine⟨?_,?_⟩
       . simp only[d',J,aR];split_ifs with h1 h2 h2
         . exact hd1
         . have Z:d≠earD:=fun a4=>L (a4▸cl _ _)
           have:¬(d.1.val=k.val/\d.2.val=k.val+2):=by rintro⟨ha,hb⟩;apply Z;ext<;>simp[earD,ha,hb]
           omega
         . omega
         . omega
       . rintro⟨h0,hl⟩;apply Y;simp only[d',J,aR] at h0 hl;split_ifs at h0 hl<;>omega
      have H:d'∉T.1:=fun h=>
       L (ca (aL ⟨d',h,A⟩))
      obtain⟨e,N,K⟩:=T.2.2.2 d' G H;refine⟨J (cn n k) e,ca (aL ⟨e,N,rfl⟩),?_⟩;rw[←A,gU];exact K⟩
def aN (n:ℕ) (k:Fin n) (T:Tri (n+1)):Tri n:=push (aO n k) (dv n k) (dS n k) T
lemma fm {n:ℕ} (B:3<=n) (k:Fin n) (hk:k.val+1 < n) (T:Tri n) :aN n k (cO B k hk T)=T:=by
 apply aV;intro e he;simp only[aN,push,bO,cO,bD,bc,aQ] at he;obtain⟨⟨d,rfl | ⟨A,C,rfl⟩,rfl⟩,i⟩:=he
 . exfalso;have h1:=i.1;simp only[J,aR] at h1;split_ifs at h1<;>omega
 . have:J (aO n k) (J (cn n k) A)=A:=by
    ext<;>simp[J,gT]
   rwa[this]
lemma jx {n:ℕ} (E:3<=n) (k:Fin n) (hk:k.val+1 < n) (U:Tri (n+1)) (i:(⟨k.val,by omega⟩,⟨k.val+2,by omega⟩)∈U.1) :cO E k hk (aN n k U)=U:=by
 apply aV;intro d D;simp only[cO,aQ,bc] at D;rcases D with rfl|⟨e,he,rfl⟩
 . exact i
 . simp only[aN,push,bO,bD,bc] at he;obtain⟨⟨x,B,rfl⟩,_⟩:=he;have A:=eT (w:=⟨k.val+1,by omega⟩) (by simp) (by simp;omega) (by simpa using i) x B
   have G:x.1.val≠k.val+1:=fun h=>A.1 (ad h);have H:x.2.val≠k.val+1:=fun h=>A.2 (ad h);have C:J (cn n k) (J (aO n k) x)=x:=by ext<;>simp only[J,dD,aR]<;>split_ifs<;>omega
   rwa[C]
lemma jy {n:ℕ} (E:3<=n) (k:Fin n) (hk:k.val+1 < n) {T U:Tri n} (hadj:(assoc n).Adj T U) :(assoc (n+1)).Adj (cO E k hk T) (cO E k hk U):=by
 rw[dw E] at hadj;rw[dw (by omega)];have B:Function.Injective (J (cn n k)):=by intro a b H;exact al ((f5 n k).injective (af Prod.fst H)) ((f5 n k).injective (af Prod.snd H))
 have C:(cO E k hk T).1 \ (cO E k hk U).1=(T.1 \ U.1).image (J (cn n k)):=by
  ext d;simp only[cO,mem_sdiff,aQ,bc];constructor
  . rintro⟨rfl|⟨e,i,rfl⟩,D⟩
    . exact be (ab rfl) D
    . exact⟨e,⟨i,fun G=>D (ac ⟨e,G,rfl⟩)⟩,rfl⟩
  . rintro⟨e,⟨i,G⟩,rfl⟩;refine⟨ac ⟨e,i,rfl⟩,?_⟩;rintro (A|⟨e',N,A⟩)
    . have h1:=(T.2.1 e i).1;have L:(cn n k e.1).val=k.val:=aB A;have K:(cn n k e.2).val=k.val+2:=aC A;simp only[dD] at L K;split_ifs at L K<;>omega
    . exact G (B A▸N)
 rw[C,cM _ B,hadj]
lemma jz {n:ℕ} (e:3<=n) (k:Fin n) (hk:k.val+1 < n) {T U:Tri n} (hr:(assoc n).Reachable T U) :(assoc (n+1)).Reachable (cO e k hk T) (cO e k hk U)/\(assoc (n+1)).dist (cO e k hk T) (cO e k hk U)=(assoc n).dist T U:=by obtain⟨w,B⟩:=hr.exists_walk_length_eq_dist;have i:=eo (cO e k hk) (fun h=>ac (jy e k hk h)) w;have A:=fV e (aO n k) (dv n k) (dS n k) i.1;have hl:=fm e k hk T;have hr':=fm e k hk U;unfold aN at hl hr';rw[hl,hr'] at A;exact⟨i.1,cZ (B▸i.2) A.2⟩
lemma ei {n:ℕ} (hn:3<=n) (k:Fin n) (hk:k.val+1 < n) (R U:Tri (n+1)) (a5:(⟨k.val,by omega⟩,⟨k.val+2,by omega⟩)∈U.1) (G:Fin (n+1)×Fin (n+1)) (hdR:G∈R.1) (V:∀d∈R.1,(d.1.val=k.val+1\/d.2.val=k.val+1)↔d=G) (a4:(assoc n).Reachable (aN n k R) (aN n k U)) :(assoc (n+1)).Reachable R U/\(assoc (n+1)).dist R U=(assoc n).dist (aN n k R) (aN n k U)+1:=by
 let e:Fin (n+1)×Fin (n+1):=(⟨k.val,by omega⟩,⟨k.val+2,by omega⟩)
 let R':Tri (n+1):=cO hn k hk (aN n k R);have D:G.1.val=k.val+1\/G.2.val=k.val+1:=(V G hdR).mpr rfl;have C:e∉R.1:=by
  intro h;have Q:=eT (w:=⟨k.val+1,by omega⟩) (by simp) (by simp;omega) (by simpa[e] using h) G hdR
  rcases D with h1|h2
  . exact Q.1 (ad h1)
  . exact Q.2 (ad h2)
 have b6:R.1 \ R'.1⊆{G}:=by
  intro d hd;obtain⟨E,b0⟩:=cq hd;rw[bo];by_contra d1;have d2:¬(d.1.val=k.val+1\/d.2.val=k.val+1):=by intro ht;exact d1 ((V d E).mp ht)
  push Not at d2;have bz:=R.2.1 d E;have c1:=bz.1;have N:IsDiag n (J (aO n k) d):=by
   refine⟨?_,?_⟩
   . simp only[J,aR];split_ifs with h1 h2 h2
     . exact c1
     . have a7:d≠e:=fun i=>C (i▸E)
       have:¬(d.1.val=k.val/\d.2.val=k.val+2):=by rintro⟨ha,hb⟩;apply a7;ext<;>simp[e,ha,hb]
       omega
     . omega
     . omega
   . rintro⟨h0,hl⟩;apply bz.2;simp only[J,aR] at h0 hl;split_ifs at h0 hl<;>omega
  have T:J (aO n k) d∈(aN n k R).1:=bd ⟨aL ⟨d,E,rfl⟩,N⟩;have b4:J (cn n k) (J (aO n k) d)=d:=by ext<;>simp only[J,dD,aR]<;>split_ifs<;>omega
  apply b0;exact ca (aL ⟨_,T,b4⟩)
 have hdR_not_R':G∉R'.1:=by
  intro h;have Q:=eT (w:=⟨k.val+1,by omega⟩) (by simp) (by simp;omega) (by exact cl _ _) G h
  rcases D with h1|h2
  . exact Q.1 (ad h1)
  . exact Q.2 (ad h2)
 have hadj_RR':(assoc (n+1)).Adj R R':=by rw[dw (by omega)];have i:R.1 \ R'.1={G}:=Subset.antisymm b6 (singleton_subset_iff.mpr (dl ⟨hdR,hdR_not_R'⟩));rw[i,card_singleton]
 have L:=jz hn k hk a4;rw[jx hn k hk U a5] at L;have a6:(assoc (n+1)).Reachable R U:=(SimpleGraph.Adj.reachable hadj_RR').trans L.1;have d0:(assoc (n+1)).dist R U<=(assoc n).dist (aN n k R) (aN n k U)+1:=by
  obtain⟨w,hw⟩:=L.1.exists_walk_length_eq_dist
  have:=(assoc (n+1)).dist_le (dB hadj_RR' w)
  simp only[dm,hw,L.2] at this;exact this
 have K:∀{A B:Tri (n+1)} (w:(assoc (n+1)).Walk A B),e∉A.1->e∈B.1->(assoc n).dist (aN n k A) (aN n k B)+1<=w.length:=by
  intro A B w;induction w with
  | nil=>intro h1 h2;exact be h2 h1
  | @cons X Y Z hadj w ih=>
   intro b7 c2;by_cases b3:e∈Y.1
   . have b5:aN n k X=aN n k Y:=by
      rcases eh hn (aO n k) (dv n k) (dS n k) hadj with i | ⟨_,d,d',_,hd',cs⟩
      . exact i
      . exfalso;have H:e∈Y.1 \ X.1:=dl ⟨b3,b7⟩;rw[hd',bo] at H;subst H;have h1:(J (aO n k) e).1.val=k.val:=by simp only[J,aR,e];split_ifs<;>omega
        have h2:(J (aO n k) e).2.val=k.val+1:=by simp only[J,aR,e];split_ifs<;>omega
        rcases cs with ⟨a,b,c⟩|⟨a,b,c⟩<;>
         simp only[au] at a b c<;>omega
     have hrest:=eo (aN n k) (fun h=>by
      rcases eh hn (aO n k) (dv n k) (dS n k) h with i | ⟨ha,_⟩
      . exact ab i
      . exact ac ha) w
     rw[b5];simp only[dm];omega
   . have hrest:=ih b3 c2;rcases eh hn (aO n k) (dv n k) (dS n k) hadj with i | ⟨ha,_⟩
     . change aN n k X=aN n k Y at i;rw[i];simp only[dm];omega
     . change (assoc n).Adj (aN n k X) (aN n k Y) at ha;have c3:(assoc n).Reachable (aN n k Y) (aN n k Z):=(eo (aN n k) (fun h=>by
         rcases eh hn (aO n k) (dv n k) (dS n k) h with i | ⟨ha',_⟩
         . exact ab i
         . exact ac ha') w).1
       obtain⟨p,hp⟩:=c3.exists_walk_length_eq_dist;have c0:=(assoc n).dist_le (dB ha p);simp only[dm] at c0 ⊢;omega
 obtain⟨w,hw⟩:=a6.exists_walk_length_eq_dist;have bs:=K w C a5;rw[hw] at bs;exact⟨a6,cZ d0 bs⟩
def br (n:ℕ) (hn:3<=n):Tri n:=⟨univ.filter (fun d:aK n=>IsDiag n d/\d.1.val=0),by
  refine⟨fun d hd=>(ar hd).2.1,?_,?_⟩
  . intro d₁ hd₁ d₂ hd₂ hcr;have h1:d₁.1.val=0:=(ar hd₁).2.2;have h2:d₂.1.val=0:=(ar hd₂).2.2;rcases hcr with ⟨a,_,_⟩|⟨a,_,_⟩<;>simp only[au] at a<;>omega
  . intro d hd hnot;have hd1:d.1.val≠0:=fun h0=>hnot (bd ⟨bp _,hd,h0⟩)
    have hspan:=hd.1
    have hlt2:=d.2.isLt
    let e:aK n:=(⟨0,by omega⟩,⟨d.1.val+1,by omega⟩)
    have he_diag:IsDiag n e:=by
     refine⟨by simp[e];omega,?_⟩
     rintro⟨_,hl⟩;simp only[e] at hl;omega
    refine⟨e,bd ⟨bp _,he_diag,rfl⟩,?_⟩
    right;refine⟨?_,?_,?_⟩<;>simp only[e,au]<;>omega⟩
lemma f6 {n:ℕ} (hn:3<=n) (U:Tri n) :(assoc n).Reachable (br n hn) U/\(assoc n).dist (br n hn) U=(U.1.filter (fun d=>d.1.val≠0)).card:=by
 obtain⟨m,rfl⟩:=ex hn;induction m with
 | zero=>
  have hU:U=br 3 (by omega):=by apply aV;intro d E;exfalso;have h:=U.2.1 d E;have:=h.1;have:=h.2;have:=d.2.isLt;omega
  subst hU;refine⟨.refl _,?_⟩;rw[SimpleGraph.dist_self];symm;rw[dh,filter_eq_empty_iff];intro d E;simp only[br,bD] at E;simp[E.2.2]
 | succ m ih=>
  let S:=U.1.filter (fun d=>d.1.val≠0);by_cases hS:S.Nonempty
  . obtain⟨d0,b0⟩:=hS;have a6:d0∈U.1:=(ar b0).1;have d5:d0.1.val≠0:=(ar b0).2;have C:=U.2.1 d0 a6;obtain⟨w,cs,d1,e0,e3,b4⟩:=fT U C.1 (ab C) (fun e he=>U.2.2.1 d0 a6 e he);have d3:1 < w.val:=(by omega);let k:Fin (3+m):=⟨w.val-1,by omega⟩
    have hk:k.val+1 < 3+m:=(by simp[k];omega);have hear':(⟨k.val,by omega⟩,⟨k.val+2,by omega⟩)∈U.1:=by
     convert b4 using 1
     exact al (ad (by simp only[k])) (ad (by simp only[k];omega))
    let G:Fin (3+m+1)×Fin (3+m+1):=(⟨0,by omega⟩,w)
    have Q:IsDiag (3+m+1) G:=by
     refine⟨by simp[G];omega,?_⟩
     rintro⟨_,hl⟩;simp only[G] at hl;omega
    have Y:G∈(br (3+m+1) (by omega)).1:=bd ⟨bp _,Q,rfl⟩;have b3:∀d∈(br (3+m+1) (by omega)).1,(d.1.val=k.val+1\/d.2.val=k.val+1)↔d=G:=by
     intro d E;have a4:d.1.val=0:=(ar E).2.2;constructor
     . rintro (h1|h2)
       . simp[k] at h1;omega
       . exact al (ad (by simp only[G];exact a4))
          (ad (by simp only[G,k] at h2 ⊢;omega))
     . intro D;subst D;right;simp[G,k];omega
    have L:aN (3+m) k (br (3+m+1) (by omega))=br (3+m) (by omega):=(by apply aV;intro e he;simp only[aN,push,bO,br,bD,bc,bp,true_and] at he ⊢;obtain⟨⟨d,⟨_,a4⟩,rfl⟩,A⟩:=he;refine⟨A,?_⟩;simp only[J,aR,a4];rw[ao (Nat.zero_le _)]);have a5:=ih (by omega) (aN (3+m) k U);rw[←L] at a5;have X:=ei (by omega) k hk (br (3+m+1) (by omega)) U hear' G Y b3 a5.1;refine⟨X.1,?_⟩;change (assoc (3+m+1)).dist (br (3+m+1) (by omega)) U=_;rw[X.2,a5.2];let i:Fin (3+m+1)×Fin (3+m+1):=(⟨k.val,by omega⟩,⟨k.val+2,by omega⟩)
    have Z:=eT cs d1 b4;have T:(aN (3+m) k U).1.filter (fun d=>d.1.val≠0)=((U.1.filter (fun d=>d.1.val≠0)).erase i).image (J (aO (3+m) k)):=by
     ext e;simp only[aN,push,bO,bD,bc,cr];constructor
     . rintro⟨⟨⟨d,K,rfl⟩,A⟩,N⟩;have V:d.1.val≠0:=by intro h0;apply N;simp only[J,aR,h0,k];split_ifs<;>omega
       refine⟨d,⟨?_,K,V⟩,rfl⟩
       intro D;subst D;have h1:=A.1;simp only[J,aR,i,k] at h1;split_ifs at h1<;>omega
     . rintro⟨d,⟨bz,K,V⟩,rfl⟩;have d4:=U.2.1 d K;have c1:=d4.1;have bs:=Z d K;have d6:d.1.val≠w.val:=fun h=>bs.1 (ad h);have e2:d.2.val≠w.val:=fun h=>bs.2 (ad h);have A:IsDiag (3+m) (J (aO (3+m) k) d):=by
        refine⟨?_,?_⟩
        . simp only[J,aR,k];split_ifs with h1 h2 h2
          . exact c1
          . have:¬(d.1.val=k.val/\d.2.val=k.val+2):=by
             rintro⟨ha,hb⟩;apply bz;ext<;>simp[i,ha,hb]
            simp only[k] at this;omega
          . omega
          . omega
        . rintro⟨h0,_⟩;simp only[J,aR,k] at h0;split_ifs at h0<;>omega
       refine⟨⟨⟨d,K,rfl⟩,A⟩,?_⟩
       simp only[J,aR,k];split_ifs<;>omega
    have c2:Set.InjOn (J (aO (3+m) k)) ↑((U.1.filter (fun d=>d.1.val≠0)).erase i):=by
     intro c0 b5 c3 b6 D;have h1:=Z c0 (ar (dp b5)).1;have h2:=Z c3 (ar (dp b6)).1;have H:∀x y:Fin (3+m+1),x≠w->y≠w->aO (3+m) k x=aO (3+m) k y->x=y:=by intro x y hx hy d2;apply ad;have b7:(aO (3+m) k x).val=(aO (3+m) k y).val:=af Fin.val d2;have e5:x.val≠w.val:=fun h=>hx (ad h);have e4:y.val≠w.val:=fun h=>hy (ad h);simp only[aR,k] at b7;split_ifs at b7<;>omega
     exact al (H _ _ h1.1 h2.1 (af Prod.fst D)) (H _ _ h1.2 h2.2 (af Prod.snd D))
    have B:i∈U.1.filter (fun d=>d.1.val≠0):=bd ⟨hear',by simp[i,k];omega⟩
    rw[T,card_image_of_injOn c2,card_erase_of_mem B];have e1:1<=(U.1.filter (fun d=>d.1.val≠0)).card:=one_le_card.mpr ⟨i,B⟩;omega
  . have hU:U=br (3+(m+1)) (by omega):=by
     apply aV;intro d E;refine bd ⟨bp _,U.2.1 d E,?_⟩;by_contra N;exact hS ⟨d,bd ⟨E,N⟩⟩
    subst hU;have a7:S.card=0:=(by rw[dh];exact not_nonempty_iff_eq_empty.mp hS);refine⟨.refl _,?_⟩;rw[SimpleGraph.dist_self];exact a7.symm
lemma ci {n:ℕ} (e:3<=n) (T U:Tri n):(assoc n).Reachable T U:=((f6 e T).1.symm).trans (f6 e U).1
def bw {n:ℕ} (a b:Fin n) (hab:a.val+2<=b.val) (i:Fin n):Fin (b.val-a.val+1):=if h1:i.val<=a.val then ⟨0,by omega⟩ else if h2:i.val<=b.val then ⟨i.val-a.val,by omega⟩ else ⟨b.val-a.val,by omega⟩
def bA {n:ℕ} (a b:Fin n) (hab:a.val+2<=b.val) (i:Fin n) :Fin (n-(b.val-a.val)+1):=if h1:i.val<=a.val then ⟨i.val,by have:=b.isLt;omega⟩ else if h2:i.val < b.val then ⟨a.val,by have:=b.isLt;omega⟩ else ⟨i.val-(b.val-a.val-1),by have:=b.isLt;have:=i.isLt;omega⟩
lemma bV {n:ℕ} (a b:Fin n) (e:a.val+2<=b.val) (i:Fin n) :(bw a b e i).val=if i.val<=a.val then 0 else if i.val<=b.val then i.val-a.val else b.val-a.val:=by unfold bw;split_ifs<;>rfl
lemma bm {n:ℕ} (a b:Fin n) (e:a.val+2<=b.val) (i:Fin n) :(bA a b e i).val=if i.val<=a.val then i.val else if i.val < b.val then a.val else i.val-(b.val-a.val-1):=by unfold bA;split_ifs<;>rfl
lemma fn {n:ℕ} (a b:Fin n) (e:a.val+2<=b.val) :cu (bw a b e):=by intro x y i;simp only[bb,bV] at i ⊢;split_ifs<;>omega
lemma gV {n:ℕ} (a b:Fin n) (e:a.val+2<=b.val) :cz (bw a b e):=by
 intro y;refine⟨⟨a.val+y.val,by have:=b.isLt;have:=y.isLt;omega⟩,?_⟩
 ext;simp only[bV];split_ifs<;>omega
lemma f7 {n:ℕ} (a b:Fin n) (e:a.val+2<=b.val) :cu (bA a b e):=by intro x y i;simp only[bb,bm] at i ⊢;split_ifs<;>omega
lemma f8 {n:ℕ} (a b:Fin n) (e:a.val+2<=b.val) :cz (bA a b e):=by
 intro y;by_cases i:y.val<=a.val
 . refine⟨⟨y.val,by have:=a.isLt;omega⟩,?_⟩
   ext;simp only[bm,ao i]
 . refine⟨⟨y.val+(b.val-a.val-1),by have:=y.isLt;omega⟩,?_⟩
   ext;simp only[bm];rw[aj (by omega),aj (by omega)];omega
def bh {n:ℕ} (a b:Fin n) (hab:a.val+2<=b.val) (T:Tri n):Tri (b.val-a.val+1):=push (bw a b hab) (fn a b hab) (gV a b hab) T
def aG {n:ℕ} (a b:Fin n) (hab:a.val+2<=b.val) (T:Tri n) :Tri (n-(b.val-a.val)+1):=push (bA a b hab) (f7 a b hab) (f8 a b hab) T
lemma gW {n:ℕ} {a b:Fin n} (e:a.val+2<=b.val) {x y z w:Fin n} (h1:bw a b e x < bw a b e y) (h2:bw a b e y < bw a b e z) (h3:bw a b e z < bw a b e w) :bA a b e y=bA a b e z:=by
 have B:a.val < y.val:=by simp only[au,bV] at h1;split_ifs at h1<;>omega
 have A:z.val < b.val:=by simp only[au,bV] at h3;split_ifs at h3<;>omega
 have i:y.val < z.val:=by simp only[au,bV] at h2;split_ifs at h2<;>omega
 ext;simp only[bm];split_ifs<;>omega
lemma jA {n:ℕ} {a b:Fin n} (i:IsDiag n (a,b)) (T U:Tri n) :(assoc (b.val-a.val+1)).dist (bh a b i.1 T) (bh a b i.1 U)+(assoc (n-(b.val-a.val)+1)).dist (aG a b i.1 T) (aG a b i.1 U)<=(assoc n).dist T U:=by
 have b4:a.val+2<=b.val:=i.1;have b5:¬(a.val=0/\b.val+1=n):=i.2;have hn:3<=n:=by have:=b.isLt;omega
 have h1:3<=b.val-a.val+1:=by omega
 have h2:3<=n-(b.val-a.val)+1:=by have:=b.isLt;omega
 obtain⟨w,hw⟩:=(ci hn T U).exists_walk_length_eq_dist;have a4:=jp (bh a b i.1) (aG a b i.1) (fun {X Y} hadj=>by
  have b3:=eh h1 (bw a b i.1) (fn a b i.1) (gV a b i.1) hadj;have L:=eh h2 (bA a b i.1) (f7 a b i.1) (f8 a b i.1) hadj;rcases b3 with A|⟨a1,d1,b0,a5,H,a6⟩
  . rcases L with e|⟨a2,_⟩
    . exact ab ⟨A,ab e⟩
    . exact ab ⟨A,ac a2⟩
  . rcases L with e|⟨_,d2,a7,V,G,D⟩
    . exact ac ⟨a1,e⟩
    . exfalso;have K:d1=d2:=singleton_injective (a5.symm.trans V);have E:b0=a7:=singleton_injective (H.symm.trans G);subst K;subst E;rcases a6 with ⟨N,Q,Z⟩|⟨N,Q,Z⟩
      . have B:=gW i.1 N Q Z;rcases D with ⟨A,e,C⟩|⟨A,e,C⟩
        . dsimp only[J] at e;rw[B] at e;exact lt_irrefl _ e
        . dsimp only[J] at A e C;have hlt:=lt_trans A (lt_trans e C);rw[B] at hlt;exact lt_irrefl _ hlt
      . have B:=gW i.1 N Q Z;rcases D with ⟨A,e,C⟩|⟨A,e,C⟩
        . dsimp only[J] at A e C;have hlt:=lt_trans A (lt_trans e C);rw[B] at hlt;exact lt_irrefl _ hlt
        . dsimp only[J] at e;rw[B] at e;exact lt_irrefl _ e) w
 rw[←hw];exact a4.2.2
def cP {n:ℕ} (a b:Fin n) (hab:a.val+2<=b.val) (i:Fin (b.val-a.val+1)):Fin n:=⟨a.val+i.val,by have:=b.isLt;have:=i.isLt;omega⟩
def cC {n:ℕ} (a b:Fin n) (hab:a.val+2<=b.val) (i:Fin (n-(b.val-a.val)+1)) :Fin n:=if h:i.val<=a.val then ⟨i.val,by have:=a.isLt;omega⟩ else ⟨i.val+(b.val-a.val-1),by have:=b.isLt;have:=i.isLt;omega⟩
lemma bG {n:ℕ} (a b:Fin n) (e:a.val+2<=b.val) (i:Fin (b.val-a.val+1)) :(cP a b e i).val=a.val+i.val:=rfl
lemma bv {n:ℕ} (a b:Fin n) (e:a.val+2<=b.val) (i:Fin (n-(b.val-a.val)+1)) :(cC a b e i).val=if i.val<=a.val then i.val else i.val+(b.val-a.val-1):=by unfold cC;split_ifs<;>rfl
lemma gX {n:ℕ} (a b:Fin n) (e:a.val+2<=b.val) :StrictMono (cP a b e):=by intro x y h;simp only[au,bG] at h ⊢;omega
lemma gY {n:ℕ} (a b:Fin n) (e:a.val+2<=b.val) :StrictMono (cC a b e):=by intro x y h;simp only[au,bv] at h ⊢;split_ifs<;>omega
lemma jB {n:ℕ} (a b:Fin n) (e:a.val+2<=b.val) (i:Fin (b.val-a.val+1)) :bw a b e (cP a b e i)=i:=by
 have hi:=i.isLt;ext;rw[bV,bG];by_cases h0:i.val=0
 . simp[h0]
 . rw[aj (by omega),ao (by omega)];omega
lemma jC {n:ℕ} (a b:Fin n) (e:a.val+2<=b.val) (i:Fin (n-(b.val-a.val)+1)) :bA a b e (cC a b e i)=i:=by ext;simp only[bm,bv];split_ifs<;>omega
lemma bB {n:ℕ} {a b:Fin n} (e:IsDiag n (a,b)):a.val+2<=b.val:=e.1
lemma jD {n:ℕ} {a b:Fin n} (e:IsDiag n (a,b)) {d:Fin (b.val-a.val+1)×Fin (b.val-a.val+1)} (h:IsDiag (b.val-a.val+1) d) :IsDiag n (J (cP a b (bB e)) d):=by
 have h1:=h.1;have h2:=h.2;have i:=b.isLt;have A:=d.2.isLt;refine⟨by simp only[J,bG];omega,?_⟩
 rintro⟨h0,hl⟩;simp only[J,bG] at h0 hl;apply h2;exact⟨by omega,by omega⟩
lemma jE {n:ℕ} {a b:Fin n} (e:IsDiag n (a,b)) {d:Fin (n-(b.val-a.val)+1)×Fin (n-(b.val-a.val)+1)} (h:IsDiag (n-(b.val-a.val)+1) d) :IsDiag n (J (cC a b (bB e)) d):=by
 have h1:=h.1;have h2:=h.2;have i:a.val+2<=b.val:=bB e;have A:=b.isLt;refine⟨?_,?_⟩
 . simp only[J,bv];split_ifs<;>omega
 . rintro⟨h0,hl⟩;apply h2;simp only[J,bv] at h0 hl;split_ifs at h0 hl<;>omega
def a9 {n:ℕ} {a b:Fin n} (hd:IsDiag n (a,b)) (Tin:Tri (b.val-a.val+1)) (Tout:Tri (n-(b.val-a.val)+1)):Tri n:=⟨insert (a,b) (Tin.1.image (J (cP a b (bB hd)))∪ Tout.1.image (J (cC a b (bB hd)))),by
  have hab:a.val+2<=b.val:=bB hd
  have hin_range:∀d∈Tin.1,a.val<=(cP a b hab d.1).val/\(cP a b hab d.2).val<=b.val/\J (cP a b hab) d≠(a,b):=by
   intro d N;have h1:=(Tin.2.1 d N).1;have h2:=(Tin.2.1 d N).2;have hl:=d.2.isLt;refine⟨by simp[bG],by simp[bG];omega,?_⟩
   intro Z;have p1:a.val+d.1.val=a.val:=aB Z;have p2:a.val+d.2.val=b.val:=aC Z;apply h2;exact⟨by omega,by omega⟩
  have i:∀x:Fin (n-(b.val-a.val)+1),(cC a b hab x).val<=a.val\/b.val<=(cC a b hab x).val:=by intro x;simp only[bv];split_ifs<;>omega
  have D:∀d∈Tin.1,∀e∈Tout.1,¬Crosses (J (cP a b hab) d) (J (cC a b hab) e):=by
   intro d N e _ C;obtain⟨ha,hb,_⟩:=hin_range d N;have he1:=i e.1;have he2:=i e.2;rcases C with ⟨Q,T,U⟩|⟨Q,T,U⟩<;>
   simp only[J,au] at Q T U<;>omega
  have H:∀d∈Tin.1,¬Crosses (a,b) (J (cP a b hab) d):=by
   intro d N C;obtain⟨ha,hb,_⟩:=hin_range d N;rcases C with ⟨Q,T,U⟩|⟨Q,T,U⟩<;>
   simp only[J,au] at Q T U<;>omega
  have E:∀e∈Tout.1,¬Crosses (a,b) (J (cC a b hab) e):=by
   intro e _ C;have he1:=i e.1;have he2:=i e.2;rcases C with ⟨Q,T,U⟩|⟨Q,T,U⟩<;>
   simp only[J,au] at Q T U<;>omega
  refine⟨?_,?_,?_⟩
  . intro d hmem;rcases aQ.mp hmem with rfl|hun
    . exact hd
    . rcases cg hun with hi|ho
      . obtain⟨x,A,rfl⟩:=an hi;exact jD hd (Tin.2.1 x A)
      . obtain⟨x,A,rfl⟩:=an ho;exact jE hd (Tout.2.1 x A)
  . intro b0 h₁ b4 h₂;rcases aQ.mp h₁ with rfl|hu1<;>
    rcases aQ.mp h₂ with rfl|hu2
    . exact eS _
    . rcases cg hu2 with hi|ho
      . obtain⟨x,A,rfl⟩:=an hi;exact H x A
      . obtain⟨x,A,rfl⟩:=an ho;exact E x A
    . rcases cg hu1 with hi|ho
      . obtain⟨x,A,rfl⟩:=an hi;exact fun h=>H x A (eB h)
      . obtain⟨x,A,rfl⟩:=an ho;exact fun h=>E x A (eB h)
    . rcases cg hu1 with a5|ho1<;>
      rcases cg hu2 with a4|ho2
      . obtain⟨x,A,rfl⟩:=an a5;obtain⟨y,Y,rfl⟩:=an a4;simp only[Crosses,J,(gX a b hab).lt_iff_lt];exact Tin.2.2.1 x A y Y
      . obtain⟨x,A,rfl⟩:=an a5;obtain⟨y,Y,rfl⟩:=an ho2;exact D x A y Y
      . obtain⟨x,A,rfl⟩:=an ho1;obtain⟨y,Y,rfl⟩:=an a4;exact fun h=>D y Y x A (eB h)
      . obtain⟨x,A,rfl⟩:=an ho1;obtain⟨y,Y,rfl⟩:=an ho2;simp only[Crosses,J,(gY a b hab).lt_iff_lt];exact Tout.2.2.1 x A y Y
  . intro d a6 X;by_cases L:Crosses d (a,b)
    . exact⟨(a,b),cl _ _,L⟩
    . have b3:=a6.1;have a7:=a6.2;have b6:=b.isLt;have V:d≠(a,b):=fun Z=>X (Z▸cl _ _);by_cases b7:a.val<=d.1.val/\d.2.val<=b.val
      . let d':Fin (b.val-a.val+1)×Fin (b.val-a.val+1):=
         (⟨d.1.val-a.val,by omega⟩,⟨d.2.val-a.val,by omega⟩)
        have hl:J (cP a b hab) d'=d:=by ext<;>(simp only[J,bG,d'];omega)
        have B:IsDiag (b.val-a.val+1) d':=by
         refine⟨by simp[d'];omega,?_⟩
         rintro⟨h0,K⟩;simp only[d'] at h0 K;apply V;exact al (ad (by dsimp;omega)) (ad (by dsimp;omega))
        have G:d'∉Tin.1:=fun h=>
         X (ca (bJ _ (aL ⟨d',h,hl⟩)))
        obtain⟨e,he,C⟩:=Tin.2.2.2 d' B G;refine⟨J (cP a b hab) e,ca (bJ _ (aL ⟨e,he,rfl⟩)),?_⟩;rw[←hl];simpa only[Crosses,J,(gX a b hab).lt_iff_lt] using C
      . have b5:(d.1.val<=a.val\/b.val<=d.1.val)/\(d.2.val<=a.val\/b.val<=d.2.val):=by
         have:¬(a.val < d.1.val/\d.1.val < b.val/\b.val < d.2.val):=fun h=>
          L (ac ⟨au.mpr h.1,au.mpr h.2.1,au.mpr h.2.2⟩)
         have:¬(d.1.val < a.val/\a.val < d.2.val/\d.2.val < b.val):=fun h=>
          L (ab ⟨au.mpr h.1,au.mpr h.2.1,au.mpr h.2.2⟩)
         omega
        let d':=J (bA a b hab) d;have hl:J (cC a b hab) d'=d:=by ext<;>simp only[J,d',bv,bm]<;>split_ifs<;>omega
        have B:IsDiag (n-(b.val-a.val)+1) d':=by
         refine⟨?_,?_⟩
         . simp only[d',J,bm];have hne_ab':¬(d.1.val=a.val/\d.2.val=b.val):=(by rintro⟨ha,hb⟩;apply V;exact al (ad ha) (ad hb));split_ifs<;>omega
         . rintro⟨h0,K⟩;apply a7;simp only[d',J,bm] at h0 K;split_ifs at h0 K<;>omega
        have G:d'∉Tout.1:=fun h=>
         X (ca (bR _ (aL ⟨d',h,hl⟩)))
        obtain⟨e,he,C⟩:=Tout.2.2.2 d' B G;refine⟨J (cC a b hab) e,ca (bR _ (aL ⟨e,he,rfl⟩)),?_⟩;rw[←hl];simpa only[Crosses,J,(gY a b hab).lt_iff_lt] using C⟩
lemma fo {n:ℕ} {a b:Fin n} (A:IsDiag n (a,b)) (B:Tri (b.val-a.val+1)) (C:Tri (n-(b.val-a.val)+1)) :bh a b A.1 (a9 A B C)=B:=by
 apply aV;intro e he;simp only[bh,push,bO,a9,bD,bc,aQ,bi] at he;obtain⟨⟨d,rfl | (⟨x,D,rfl⟩ | ⟨x,D,rfl⟩),rfl⟩,i⟩:=he
 . exfalso;have h1:=i.1;have h2:=i.2;simp only[J,bV] at h1 h2;apply h2;split_ifs<;>omega
 . have:J (bw a b A.1) (J (cP a b A.1) x)=x:=by
    ext<;>simp[J,jB]
   rwa[this]
 . exfalso;have h1:=i.1;have h2:=i.2;simp only[J,bV,bv] at h1 h2;split_ifs at h1 h2<;>omega
lemma ej {n:ℕ} {a b:Fin n} (i:IsDiag n (a,b)) (E:Tri (b.val-a.val+1)) (B:Tri (n-(b.val-a.val)+1)) :aG a b i.1 (a9 i E B)=B:=by
 apply aV;intro e he;simp only[aG,push,bO,a9,bD,bc,aQ,bi] at he;obtain⟨⟨d,rfl | (⟨x,G,rfl⟩ | ⟨x,G,rfl⟩),rfl⟩,A⟩:=he
 . exfalso;have h1:=A.1;have D:a.val+2<=b.val:=i.1;simp only[J,bm] at h1;split_ifs at h1<;>omega
 . exfalso;have h1:=A.1;have D:a.val+2<=b.val:=i.1;have K:=x.1.isLt;have L:=x.2.isLt;have C:∀y:Fin (b.val-a.val+1),a.val<=(bA a b i.1 (cP a b i.1 y)).val/\(bA a b i.1 (cP a b i.1 y)).val<=a.val+1:=by
    intro y;have Q:=y.isLt;rw[bm,bG];by_cases h0:y.val=0
    . simp[h0]
    . by_cases hlt:a.val+y.val < b.val
      . rw[aj (by omega),ao hlt];omega
      . rw[aj (by omega),aj hlt];omega
   have H:=C x.1;have N:=C x.2;simp only[J] at h1;omega
 . have:J (bA a b i.1) (J (cC a b i.1) x)=x:=by
    ext<;>simp[J,jC]
   rwa[this]
lemma fp {n:ℕ} {a b:Fin n} (i:IsDiag n (a,b)) (T:Tri n) (E:(a,b)∈T.1) :a9 i (bh a b i.1 T) (aG a b i.1 T)=T:=by
 apply aV;intro d hmem;simp only[a9,aQ,bi,bc] at hmem;rcases hmem with rfl|(⟨x,G,rfl⟩|⟨x,G,rfl⟩)
 . exact E
 . simp only[bh,push,bO,bD,bc] at G;obtain⟨⟨e,B,rfl⟩,A⟩:=G;have C:=T.2.2.1 (a,b) E e B;have h1:(bw a b i.1 e.1).val+2<=(bw a b i.1 e.2).val:=A.1;have h2:¬((bw a b i.1 e.1).val=0/\(bw a b i.1 e.2).val+1=b.val-a.val+1):=A.2;have a4:a.val+2<=b.val:=i.1;have X:a.val<=e.1.val/\e.2.val<=b.val:=by
    have Y:¬(a.val < e.1.val/\e.1.val < b.val/\b.val < e.2.val):=fun h=>
     C (ab ⟨au.mpr h.1,au.mpr h.2.1,au.mpr h.2.2⟩)
    have V:¬(e.1.val < a.val/\a.val < e.2.val/\e.2.val < b.val):=fun h=>
     C (ac ⟨au.mpr h.1,au.mpr h.2.1,au.mpr h.2.2⟩)
    have Z:e.1.val < e.2.val:=au.mp (b8 (T.2.1 e B));have Q:e.1.val < b.val:=by
     by_contra a6;have D:(bw a b i.1 e.1).val=b.val-a.val:=by rw[bV];split_ifs<;>omega
     have K:(bw a b i.1 e.2).val=b.val-a.val:=by rw[bV];split_ifs<;>omega
     omega
    have L:a.val < e.2.val:=(by by_contra a7;have D:(bw a b i.1 e.1).val=0:=(by rw[bV,ao (by omega)]);have K:(bw a b i.1 e.2).val=0:=(by rw[bV,ao (by omega)]);omega);by_cases b0:e.1.val < a.val
    . have U:b.val<=e.2.val:=by omega
      have D:(bw a b i.1 e.1).val=0:=(by rw[bV,ao (by omega)]);have K:(bw a b i.1 e.2).val=b.val-a.val:=by rw[bV];split_ifs<;>omega
      exfalso;exact h2 ⟨D,by omega⟩
    . by_cases U:b.val < e.2.val
      . have h1a':e.1.val<=a.val:=by omega
        have D:(bw a b i.1 e.1).val=0:=(by rw[bV,ao (by omega)]);have K:(bw a b i.1 e.2).val=b.val-a.val:=(by rw[bV,aj (by omega),aj (by omega)]);exfalso;exact h2 ⟨D,by omega⟩
      . omega
   have N:=(T.2.1 e B).1;have H:J (cP a b i.1) (J (bw a b i.1) e)=e:=by ext<;>simp only[J,bG,bV]<;>split_ifs<;>omega
   rwa[H]
 . simp only[aG,push,bO,bD,bc] at G;obtain⟨⟨e,B,rfl⟩,A⟩:=G;have C:=T.2.2.1 (a,b) E e B;have h1:=A.1;have E:a.val+2<=b.val:=i.1;simp only[J,bm] at h1;have a5:(e.1.val<=a.val\/b.val<=e.1.val)/\(e.2.val<=a.val\/b.val<=e.2.val):=by
    have Y:¬(a.val < e.1.val/\e.1.val < b.val/\b.val < e.2.val):=fun h=>
     C (ab ⟨au.mpr h.1,au.mpr h.2.1,au.mpr h.2.2⟩)
    have V:¬(e.1.val < a.val/\a.val < e.2.val/\e.2.val < b.val):=fun h=>
     C (ac ⟨au.mpr h.1,au.mpr h.2.1,au.mpr h.2.2⟩)
    have N:=(T.2.1 e B).1;split_ifs at h1<;>omega
   have H:J (cC a b i.1) (J (bA a b i.1) e)=e:=by ext<;>simp only[J,bv,bm]<;>split_ifs<;>omega
   rwa[H]
lemma gZ {n:ℕ} {a b:Fin n} (B:IsDiag n (a,b)) {i A:Tri (b.val-a.val+1)} (e:Tri (n-(b.val-a.val)+1)) (hadj:(assoc (b.val-a.val+1)).Adj i A) :(assoc n).Adj (a9 B i e) (a9 B A e):=by
 have V:a.val+2<=b.val:=B.1;have U:3<=n:=by have:=b.isLt;omega
 have h1:3<=b.val-a.val+1:=by omega
 rw[dw h1] at hadj;rw[dw U];have G:(a9 B i e).1 \ (a9 B A e).1⊆ (i.1 \ A.1).image (J (cP a b B.1)):=by
  intro d hmem;obtain⟨D,C⟩:=cq hmem;simp only[a9,aQ,bi,bc] at D C;rcases D with rfl|(⟨x,H,rfl⟩|⟨x,H,rfl⟩)
  . exact be (ab rfl) C
  . exact aL ⟨x,dl ⟨H,fun L=>C (ac (ab ⟨x,L,rfl⟩))⟩,rfl⟩
  . exact be (ac (ac ⟨x,H,rfl⟩)) C
 have X:((a9 B i e).1 \ (a9 B A e).1).card<=1:=by
  calc ((a9 B i e).1 \ (a9 B A e).1).card
    <=((i.1 \ A.1).image (J (cP a b B.1))).card:=card_le_card G
    _<=(i.1 \ A.1).card:=card_image_le
    _=1:=hadj
 have K:a9 B i e≠a9 B A e:=by intro Q;have N:=af (bh a b B.1) Q;rw[fo,fo] at N;rw[N,Finset.sdiff_self,card_empty] at hadj;omega
 have T:0 < ((a9 B i e).1 \ (a9 B A e).1).card:=by by_contra h0;have E:(a9 B i e).1 \ (a9 B A e).1=∅:=dh.mp (by omega);exact K (aV (sdiff_eq_empty_iff_subset.mp E))
 omega
lemma g4 {n:ℕ} {a b:Fin n} (B:IsDiag n (a,b)) (A:Tri (b.val-a.val+1)) {e i:Tri (n-(b.val-a.val)+1)} (hadj:(assoc (n-(b.val-a.val)+1)).Adj e i) :(assoc n).Adj (a9 B A e) (a9 B A i):=by
 have X:a.val+2<=b.val:=B.1;have U:¬(a.val=0/\b.val+1=n):=B.2;have V:3<=n:=by have:=b.isLt;omega
 have h2:3<=n-(b.val-a.val)+1:=by have:=b.isLt;omega
 rw[dw h2] at hadj;rw[dw V];have H:(a9 B A e).1 \ (a9 B A i).1⊆ (e.1 \ i.1).image (J (cC a b B.1)):=by
  intro d hmem;obtain⟨D,C⟩:=cq hmem;simp only[a9,aQ,bi,bc] at D C;rcases D with rfl|(⟨x,G,rfl⟩|⟨x,G,rfl⟩)
  . exact be (ab rfl) C
  . exact be (ac (ab ⟨x,G,rfl⟩)) C
  . exact aL ⟨x,dl ⟨G,fun L=>C (ac (ac ⟨x,L,rfl⟩))⟩,rfl⟩
 have Y:((a9 B A e).1 \ (a9 B A i).1).card<=1:=by
  calc ((a9 B A e).1 \ (a9 B A i).1).card
    <=((e.1 \ i.1).image (J (cC a b B.1))).card:=card_le_card H
    _<=(e.1 \ i.1).card:=card_image_le
    _=1:=hadj
 have K:a9 B A e≠a9 B A i:=by intro Q;have N:=af (aG a b B.1) Q;rw[ej,ej] at N;rw[N,Finset.sdiff_self,card_empty] at hadj;omega
 have T:0 < ((a9 B A e).1 \ (a9 B A i).1).card:=by by_contra h0;have E:(a9 B A e).1 \ (a9 B A i).1=∅:=dh.mp (by omega);exact K (aV (sdiff_eq_empty_iff_subset.mp E))
 omega
lemma dJ {n:ℕ} {a b:Fin n} (e:IsDiag n (a,b)) (T U:Tri n) (C:(a,b)∈T.1) (H:(a,b)∈U.1) :(assoc n).dist T U=(assoc (b.val-a.val+1)).dist (bh a b e.1 T) (bh a b e.1 U)+(assoc (n-(b.val-a.val)+1)).dist (aG a b e.1 T) (aG a b e.1 U):=by
 have N:a.val+2<=b.val:=e.1;have G:¬(a.val=0/\b.val+1=n):=e.2;have h1:3<=b.val-a.val+1:=by omega
 have h2:3<=n-(b.val-a.val)+1:=by have:=b.isLt;omega
 have Z:=jA e T U;obtain⟨K,V⟩:=(ci h1 (bh a b e.1 T) (bh a b e.1 U)).exists_walk_length_eq_dist;obtain⟨D,Q⟩:=(ci h2 (aG a b e.1 T) (aG a b e.1 U)).exists_walk_length_eq_dist;have hl:=eo (fun X=>a9 e X (aG a b e.1 T)) (fun h=>ac (gZ e _ h)) K;have hr:=eo (fun Y=>a9 e (bh a b e.1 U) Y) (fun h=>ac (g4 e _ h)) D;obtain⟨L,B⟩:=hl.1.exists_walk_length_eq_dist;obtain⟨E,A⟩:=hr.1.exists_walk_length_eq_dist;have i:=(assoc n).dist_le (L.append E);rw[SimpleGraph.Walk.length_append,B,A] at i;rw[fp e T C] at hl i;rw[fp e U H] at hr i;omega
def O {m n:ℕ} (h:m=n) (T:Tri m):Tri n:=h▸T
lemma g5 {e A n:ℕ} (h₁:e=n) (h₂:A=n) (B:Tri e) (i:Tri A) (h:∀d:aK n,(⟨d.1.val,by omega⟩,⟨d.2.val,by omega⟩)∈B.1↔ (⟨d.1.val,by omega⟩,⟨d.2.val,by omega⟩)∈i.1) :O h₁ B=O h₂ i:=by subst h₁;subst h₂;apply cN;ext d;exact h d
def aS:ℕ->ℕ
 | 0=>1
 | m+1=>∑i:Fin (m+1),aS i.val*aS (m-i.val)
lemma eW:aS 0=1:=by simp[aS]
lemma g6 (m:ℕ) :aS (m+1)=∑i∈range (m+1),aS i*aS (m-i):=by rw[aS];exact Fin.sum_univ_eq_sum_range (fun i=>aS i*aS (m-i)) (m+1)
lemma ek (n:ℕ):Finite (Tri n):=by unfold Tri;infer_instance
lemma jF:Nat.card (Tri 2)=1:=by
 have hun:Unique (Tri 2):=
  {default:=⟨∅,by
   refine⟨fun _ h=>be h (bE _),
    fun _ h=>be h (bE _),?_⟩
   intro d e _;exfalso;have h1:=e.1;have h2:=d.2.isLt;omega⟩
   uniq:=fun T=>by
    apply cN;apply eq_empty_iff_forall_notMem.mpr
    intro d e;have h1:=(T.2.1 d e).1;have h2:=d.2.isLt;omega}
 exact Nat.card_unique
lemma g7 {m:ℕ} (T:Tri (m+3)) :∃! i:Fin (m+1),(i.val=0\/(⟨0,by omega⟩,⟨i.val+1,by omega⟩)∈T.1)/\(i.val=m\/(⟨i.val+1,by omega⟩,⟨m+2,by omega⟩)∈T.1):=by
 let S:bf (Fin (m+1)):=
  univ.filter (fun i=>i.val=0\/(⟨0,by omega⟩,⟨i.val+1,by omega⟩)∈T.1)
 have Y:S.Nonempty:=⟨⟨0,by omega⟩,bd ⟨bp _,ab rfl⟩⟩
 let A:=S.max' Y;have B:A.val=0\/(⟨0,by omega⟩,⟨A.val+1,by omega⟩)∈T.1:=(ar (max'_mem S Y)).2
 have C:A.val=m\/(⟨A.val+1,by omega⟩,⟨m+2,by omega⟩)∈T.1:=by
  by_cases hm:A.val=m
  . exact ab hm
  . right;by_contra N;have G:IsDiag (m+3) (⟨A.val+1,by omega⟩,⟨m+2,by omega⟩):=⟨by dsimp;omega,by rintro⟨h0,_⟩;dsimp at h0;omega⟩
    obtain⟨e,H,X⟩:=T.2.2.2 _ G N;have K:e.1.val < A.val+1/\A.val+1 < e.2.val/\e.2.val < m+2:=by
     rcases X with ⟨L,Q,V⟩|⟨L,Q,V⟩<;>simp only[au] at L Q V
     . have:=e.2.isLt;omega
     . exact⟨L,Q,V⟩
    have U:e.1.val=0:=by
     rcases B with h0|hmem
     . omega
     . by_contra a6;apply T.2.2.1 _ hmem e H;left;refine⟨?_,?_,?_⟩<;>simp only[au]<;>omega
    let j:Fin (m+1):=⟨e.2.val-1,by omega⟩
    have E:j∈S:=(by refine bd ⟨bp _,ac ?_⟩;convert H using 1;exact al (ad (by dsimp;omega)) (ad (by simp only[j];omega)));have:j.val<=A.val:=bb.mp (le_max' S j E);simp only[j] at this;omega
 refine⟨A,⟨B,C⟩,?_⟩
 intro j ⟨Z,a5⟩;by_contra a4;have D:j.val≠A.val:=fun h=>a4 (ad h);rcases Nat.lt_or_gt_of_ne D with hlt|hlt
 . have h1:(⟨0,by omega⟩,⟨A.val+1,by omega⟩)∈T.1:=
    B.resolve_left (by omega)
   have h2:(⟨j.val+1,by omega⟩,⟨m+2,by omega⟩)∈T.1:=a5.resolve_left (by omega)
   apply T.2.2.1 _ h1 _ h2;left;refine⟨?_,?_,?_⟩<;>simp only[au]<;>omega
 . have h1:(⟨0,by omega⟩,⟨j.val+1,by omega⟩)∈T.1:=
    Z.resolve_left (by omega)
   have h2:(⟨A.val+1,by omega⟩,⟨m+2,by omega⟩)∈T.1:=C.resolve_left (by omega)
   apply T.2.2.1 _ h1 _ h2;left;refine⟨?_,?_,?_⟩<;>simp only[au]<;>omega
noncomputable def jG (m:ℕ) :Tri (m+3) ≃ Σ i:Fin (m+1),Tri (i.val+2)×Tri (m-i.val+2):=by
 let B (i:Fin (m+1)) (x:Fin (i.val+2)):Fin (m+3):=⟨x.val,by omega⟩
 let A (i:Fin (m+1)) (x:Fin (m-i.val+2)):Fin (m+3):=
  ⟨i.val+1+x.val,by omega⟩
 have G:∀i,StrictMono (B i):=fun _ _ _ h=>h;have E:∀i,StrictMono (A i):=fun _ _ _ h=>by
  simp only[au,A] at h ⊢;omega
 let eL (i:Fin (m+1)):Fin (m+3)×Fin (m+3):=(⟨0,by omega⟩,⟨i.val+1,by omega⟩)
 let eR (i:Fin (m+1)):Fin (m+3)×Fin (m+3):=(⟨i.val+1,by omega⟩,⟨m+2,by omega⟩)
 let X:(Σ i:Fin (m+1),Tri (i.val+2)×Tri (m-i.val+2))->Tri (m+3):=
  fun⟨i,TL,TR⟩=>
   let sL:bf (Fin (m+3)×Fin (m+3)):=
    (if 1<=i.val then {eL i} else ∅)∪TL.1.image (J (B i))
   let sR:bf (Fin (m+3)×Fin (m+3)):=
    (if i.val < m then {eR i} else ∅)∪TR.1.image (J (A i))
   ⟨sL∪sR,by
    have b3:∀d∈sL,d.2.val<=i.val+1/\IsDiag (m+3) d:=by
     intro d hd;rcases cg hd with h1|h2
     . split_ifs at h1 with hi
       . rw[bo] at h1;subst h1;exact⟨aw,⟨by dsimp[eL];omega,by rintro⟨_,hl⟩;dsimp[eL] at hl;omega⟩⟩
       . exact be h1 (bE _)
     . obtain⟨x,V,rfl⟩:=an h2;have d2:=(TL.2.1 x V).1;have b7:=x.2.isLt;refine⟨by dsimp[J,B];omega,⟨by dsimp[J,B];omega,by rintro⟨_,hl⟩;dsimp[J,B] at hl;omega⟩⟩
    have b4:∀d∈sR,i.val+1<=d.1.val/\IsDiag (m+3) d:=by
     intro d hd;rcases cg hd with h1|h2
     . split_ifs at h1 with hi
       . rw[bo] at h1;subst h1;exact⟨aw,⟨by dsimp[eR];omega,by rintro⟨h0,_⟩;dsimp[eR] at h0;omega⟩⟩
       . exact be h1 (bE _)
     . obtain⟨x,V,rfl⟩:=an h2;have d2:=(TR.2.1 x V).1;refine⟨by dsimp[J,A];omega,⟨by dsimp[J,A];omega,by rintro⟨h0,_⟩;dsimp[J,A] at h0;omega⟩⟩
    have d0:∀d∈sL,∀e∈sR,¬Crosses d e:=by intro d hd e he D;have h1:=(b3 d hd).1;have h2:=(b4 e he).1;have hd1:=(b3 d hd).2.1;have he1:=(b4 e he).2.1;rcases D with ⟨H,K,L⟩|⟨H,K,L⟩<;>simp only[au] at H K L<;>omega
    have e3:∀U∈sL,∀N∈sL,¬Crosses U N:=by
     intro U h₁ N h₂;rcases cg h₁ with a₁|b₁<;>
     rcases cg h₂ with a₂|b₂
     . split_ifs at a₁ a₂ with hi
       . rw[bo] at a₁ a₂;subst a₁;subst a₂;exact eS _
       . exact be a₁ (bE _)
     . split_ifs at a₁ with hi
       . rw[bo] at a₁;subst a₁;obtain⟨x,_,rfl⟩:=an b₂;intro D;have b7:=x.2.isLt;rcases D with ⟨H,K,L⟩|⟨H,K,L⟩<;>
         simp only[eL,J,B,au] at H K L<;>omega
       . exact be a₁ (bE _)
     . split_ifs at a₂ with hi
       . rw[bo] at a₂;subst a₂;obtain⟨x,_,rfl⟩:=an b₁;intro D;have b7:=x.2.isLt;rcases D with ⟨H,K,L⟩|⟨H,K,L⟩<;>
         simp only[eL,J,B,au] at H K L<;>omega
       . exact be a₂ (bE _)
     . obtain⟨x,V,rfl⟩:=an b₁;obtain⟨y,hy,rfl⟩:=an b₂;simp only[Crosses,J,(G i).lt_iff_lt];exact TL.2.2.1 x V y hy
    have e1:∀U∈sR,∀N∈sR,¬Crosses U N:=by
     intro U h₁ N h₂;rcases cg h₁ with a₁|b₁<;>
     rcases cg h₂ with a₂|b₂
     . split_ifs at a₁ a₂ with hi
       . rw[bo] at a₁ a₂;subst a₁;subst a₂;exact eS _
       . exact be a₁ (bE _)
     . split_ifs at a₁ with hi
       . rw[bo] at a₁;subst a₁;obtain⟨x,_,rfl⟩:=an b₂;intro D;have b7:=x.2.isLt;rcases D with ⟨H,K,L⟩|⟨H,K,L⟩<;>
         simp only[eR,J,A,au] at H K L<;>omega
       . exact be a₁ (bE _)
     . split_ifs at a₂ with hi
       . rw[bo] at a₂;subst a₂;obtain⟨x,_,rfl⟩:=an b₁;intro D;have b7:=x.2.isLt;rcases D with ⟨H,K,L⟩|⟨H,K,L⟩<;>
         simp only[eR,J,A,au] at H K L<;>omega
       . exact be a₂ (bE _)
     . obtain⟨x,V,rfl⟩:=an b₁;obtain⟨y,hy,rfl⟩:=an b₂;simp only[Crosses,J,(E i).lt_iff_lt];exact TR.2.2.1 x V y hy
    refine⟨?_,?_,?_⟩
    . intro d hd;rcases cg hd with h|h
      . exact (b3 d h).2
      . exact (b4 d h).2
    . intro U h₁ N h₂;rcases cg h₁ with a₁|b₁<;>
      rcases cg h₂ with a₂|b₂
      . exact e3 U a₁ N a₂
      . exact d0 U a₁ N b₂
      . exact fun h=>d0 N a₂ U b₁ (eB h)
      . exact e1 U b₁ N b₂
    . intro d a6 Y;have hd1:=a6.1;have e4:=a6.2;by_cases hL:d.2.val<=i.val+1
      . have f3:¬(d.1.val=0/\d.2.val=i.val+1):=by
         rintro⟨h0,hl⟩;apply Y;apply bJ;apply bJ;rw[ao (by omega),bo];exact al (ad h0) (ad hl)
        let d':Fin (i.val+2)×Fin (i.val+2):=(⟨d.1.val,by omega⟩,⟨d.2.val,by omega⟩)
        have cs:J (B i) d'=d:=by ext<;>rfl
        have b0:IsDiag (i.val+2) d':=⟨hd1,by rintro⟨h0,hl⟩;simp only[d'] at h0 hl;exact f3 ⟨h0,by omega⟩⟩
        have b6:d'∉TL.1:=fun hm=>
         Y (bJ _ (bR _ (aL ⟨d',hm,cs⟩)))
        obtain⟨e,he,D⟩:=TL.2.2.2 d' b0 b6;refine⟨J (B i) e,bJ _ (bR _ (aL ⟨e,he,rfl⟩)),?_⟩;rw[←cs];simpa only[Crosses,J,(G i).lt_iff_lt] using D
      . by_cases hR:i.val+1<=d.1.val
        . have f2:¬(d.1.val=i.val+1/\d.2.val=m+2):=by
           rintro⟨h0,hl⟩;apply Y;apply bR;apply bJ;rw[ao (by omega),bo];exact al (ad h0) (ad hl)
          let d':Fin (m-i.val+2)×Fin (m-i.val+2):=
           (⟨d.1.val-(i.val+1),by omega⟩,⟨d.2.val-(i.val+1),by omega⟩)
          have cs:J (A i) d'=d:=by ext<;>(simp only[J,A,d'];omega)
          have b0:IsDiag (m-i.val+2) d':=by
           refine⟨by simp only[d'];omega,?_⟩
           rintro⟨h0,hl⟩;simp only[d'] at h0 hl;exact f2 ⟨by omega,by omega⟩
          have b6:d'∉TR.1:=fun hm=>
           Y (bR _ (bR _ (aL ⟨d',hm,cs⟩)))
          obtain⟨e,he,D⟩:=TR.2.2.2 d' b0 b6;refine⟨J (A i) e,bR _ (bR _ (aL ⟨e,he,rfl⟩)),?_⟩;rw[←cs];simpa only[Crosses,J,(E i).lt_iff_lt] using D
        . by_cases h5:d.1.val=0
          . refine⟨eR i,bR _ (bJ _
             (by rw[ao (by omega)];exact ct _)),?_⟩
            left;refine⟨?_,?_,?_⟩<;>simp only[eR,au]<;>omega
          . refine⟨eL i,bJ _ (bJ _
             (by rw[ao (by omega)];exact ct _)),?_⟩
            right;refine⟨?_,?_,?_⟩<;>simp only[eL,au]<;>omega⟩
 have e6:Function.Bijective X:=by
  constructor
  . rintro⟨Q,a4,a5⟩ ⟨d3,bs,bz⟩ d6;have e5:∀(i:Fin (m+1)) (TL:Tri (i.val+2)) (TR:Tri (m-i.val+2)),(i.val=0\/eL i∈(X ⟨i,TL,TR⟩).1)/\(i.val=m\/eR i∈(X ⟨i,TL,TR⟩).1):=by
     intro i TL TR;constructor
     . by_cases hi:i.val=0
       . exact ab hi
       . right;apply bJ;apply bJ;rw[ao (by omega)];exact ct _
     . by_cases hi:i.val=m
       . exact ab hi
       . right;apply bR;apply bJ;rw[ao (by omega)];exact ct _
    have e2:Q=d3:=(by obtain⟨_,_,d4⟩:=g7 (X ⟨Q,a4,a5⟩);exact (d4 Q (e5 Q a4 a5)).trans (d4 d3 (by rw[d6];exact e5 d3 bs bz)).symm);subst e2;have fc:a4=bs:=by
     apply aV;intro x V;have hmem:J (B Q) x∈(X ⟨Q,bs,bz⟩).1:=(by rw[←d6];exact bJ _ (bR _ (aL ⟨x,V,rfl⟩)));have b7:=(a4.2.1 x V).2;have f1:=x.2.isLt;rcases cg hmem with hL|hR
     . rcases cg hL with C|him
       . split_ifs at C with hi
         . rw[bo] at C;exfalso;apply b7;have p1:=aB C;have p2:=aC C;simp only[eL,J,B] at p1 p2;exact⟨p1,by omega⟩
         . exact be C (bE _)
       . obtain⟨y,hy,b5⟩:=an him;have:y=x:=al ((G Q).injective (af Prod.fst b5)) ((G Q).injective (af Prod.snd b5));rwa[←this]
     . exfalso;rcases cg hR with C|him
       . split_ifs at C with hi
         . rw[bo] at C;have p1:=aB C;have d2:=(a4.2.1 x V).1;simp only[eR,J,B] at p1;omega
         . exact be C (bE _)
       . obtain⟨y,_,b5⟩:=an him;have p1:=aB b5;have d2:=(a4.2.1 x V).1;simp only[J,B,A] at p1;omega
    have g0:a5=bz:=by
     apply aV;intro x V;have hmem:J (A Q) x∈(X ⟨Q,bs,bz⟩).1:=(by rw[←d6];exact bR _ (bR _ (aL ⟨x,V,rfl⟩)));have b7:=(a5.2.1 x V).2;have f1:=x.2.isLt;rcases cg hmem with hL|hR
     . exfalso;rcases cg hL with C|him
       . split_ifs at C with hi
         . rw[bo] at C;have p2:=aC C;have d2:=(a5.2.1 x V).1;simp only[eL,J,A] at p2;omega
         . exact be C (bE _)
       . obtain⟨y,_,b5⟩:=an him;have p2:=aC b5;have d2:=(a5.2.1 x V).1;have h3:=y.2.isLt;simp only[J,B,A] at p2;omega
     . rcases cg hR with C|him
       . split_ifs at C with hi
         . rw[bo] at C;exfalso;apply b7;have p1:=aB C;have p2:=aC C;simp only[eR,J,A] at p1 p2;exact⟨by omega,by omega⟩
         . exact be C (bE _)
       . obtain⟨y,hy,b5⟩:=an him;have:y=x:=al ((E Q).injective (af Prod.fst b5)) ((E Q).injective (af Prod.snd b5));rwa[←this]
    subst fc;subst g0;rfl
  . intro T;obtain⟨i,⟨hL,hR⟩,_⟩:=g7 T;let TL:Tri (i.val+2):=
     ⟨univ.filter (fun d=>IsDiag (i.val+2) d/\J (B i) d∈T.1),by
      refine⟨fun d hd=>(ar hd).2.1,?_,?_⟩
      . intro U h₁ N h₂;have hm1:=(ar h₁).2.2;have hm2:=(ar h₂).2.2;have c0:=T.2.2.1 _ hm1 _ hm2;simpa only[Crosses,J,(G i).lt_iff_lt] using c0
      . intro d a6 Y;have d5:IsDiag (m+3) (J (B i) d):=⟨a6.1,by rintro⟨_,hl⟩;have:=d.2.isLt;simp only[J,B] at hl;omega⟩
        have e0:J (B i) d∉T.1:=fun hm=>
         Y (bd ⟨bp _,a6,hm⟩)
        obtain⟨e,Z,D⟩:=T.2.2.2 _ d5 e0;have g3:e.2.val<=i.val+1:=by
         by_contra hgt;have h1:=(T.2.1 e Z).1;have e4:=d.2.isLt;rcases hL with h4|hch
         . have:=a6.1;omega
         . have c0:=T.2.2.1 _ hch e Z;rcases D with ⟨H,K,L⟩|⟨H,K,L⟩<;>
           simp only[J,B,au] at H K L
           . by_cases he1:e.1.val=0
             . omega
             . apply c0;left;refine⟨?_,?_,?_⟩<;>simp only[au]<;>omega
           . omega
        let e':Fin (i.val+2)×Fin (i.val+2):=(⟨e.1.val,by have:=(T.2.1 e Z).1;omega⟩,⟨e.2.val,by omega⟩)
        have d1:J (B i) e'=e:=by ext<;>rfl
        have a7:IsDiag (i.val+2) e':=by
         refine⟨(T.2.1 e Z).1,?_⟩
         rintro⟨h0,hl⟩;rcases D with ⟨H,K,L⟩|⟨H,K,L⟩<;>
         simp only[J,B,au,e'] at H K L h0 hl<;>
         have:=d.2.isLt<;>omega
        refine⟨e',bd ⟨bp _,a7,d1▸Z⟩,?_⟩
        rw[←d1] at D;simpa only[Crosses,J,(G i).lt_iff_lt] using D⟩
    let TR:Tri (m-i.val+2):=
     ⟨univ.filter (fun d=>IsDiag (m-i.val+2) d/\J (A i) d∈T.1),by
      refine⟨fun d hd=>(ar hd).2.1,?_,?_⟩
      . intro U h₁ N h₂;have hm1:=(ar h₁).2.2;have hm2:=(ar h₂).2.2;have c0:=T.2.2.1 _ hm1 _ hm2;simpa only[Crosses,J,(E i).lt_iff_lt] using c0
      . intro d a6 Y;have d5:IsDiag (m+3) (J (A i) d):=⟨by simp only[J,A];have:=a6.1;omega,by rintro⟨h0,_⟩;simp only[J,A] at h0;omega⟩
        have e0:J (A i) d∉T.1:=fun hm=>
         Y (bd ⟨bp _,a6,hm⟩)
        obtain⟨e,Z,D⟩:=T.2.2.2 _ d5 e0;have g2:i.val+1<=e.1.val:=by
         by_contra hlt;have h1:=(T.2.1 e Z).1;have e4:=d.2.isLt;rcases hR with him|hch
         . have:=a6.1;omega
         . have c0:=T.2.2.1 _ hch e Z;rcases D with ⟨H,K,L⟩|⟨H,K,L⟩<;>
           simp only[J,A,au] at H K L
           . omega
           . by_cases he2:e.2.val=m+2
             . omega
             . apply c0;right;refine⟨?_,?_,?_⟩<;>simp only[au]<;>omega
        let e':Fin (m-i.val+2)×Fin (m-i.val+2):=
         (⟨e.1.val-(i.val+1),by have:=e.1.isLt;omega⟩,⟨e.2.val-(i.val+1),by have:=e.2.isLt;omega⟩)
        have d1:J (A i) e'=e:=by
         have:=(T.2.1 e Z).1
         ext<;>(simp only[J,A,e'];omega)
        have a7:IsDiag (m-i.val+2) e':=by
         refine⟨by simp only[e'];have:=(T.2.1 e Z).1;omega,?_⟩
         rintro⟨h0,hl⟩;rcases D with ⟨H,K,L⟩|⟨H,K,L⟩<;>
         simp only[J,A,au,e'] at H K L h0 hl<;>
         have:=d.2.isLt<;>omega
        refine⟨e',bd ⟨bp _,a7,d1▸Z⟩,?_⟩
        rw[←d1] at D;simpa only[Crosses,J,(E i).lt_iff_lt] using D⟩
    refine⟨⟨i,TL,TR⟩,?_⟩
    apply aV;intro d hd;rcases cg hd with g1|hdR
    . rcases cg g1 with C|him
      . split_ifs at C with hi
        . rw[bo] at C;subst C;exact hL.resolve_left (by omega)
        . exact be C (bE _)
      . obtain⟨x,V,rfl⟩:=an him;exact (ar V).2.2
    . rcases cg hdR with C|him
      . split_ifs at C with hi
        . rw[bo] at C;subst C;exact hR.resolve_left (by omega)
        . exact be C (bE _)
      . obtain⟨x,V,rfl⟩:=an him;exact (ar V).2.2
 exact (Equiv.ofBijective X e6).symm
lemma f9:∀m:ℕ,Nat.card (Tri (m+2))=aS m
 | 0=>by rw[eW];exact jF
 | m+1=>by
  have:∀k,Finite (Tri k):=ek
  rw[Nat.card_congr (jG m),Nat.card_sigma]
  simp only[Nat.card_prod,aS]
  refine sum_congr rfl fun i _=>?_
  rw[f9 i.val,f9 (m-i.val)]
lemma jH (L:ℕ) {a:ℝ} (D:0<=a) (Q:a<=1) :∑j∈range (L+1),(aS j:ℝ)*(a*(1-a))^(j+1)<=a:=by
 set x:ℝ:=a*(1-a);have Y:0<=x:=mul_nonneg D (sub_nonneg.mpr Q);induction L with
 | zero=>rw[range_one,sum_singleton,eW,Nat.cast_one,one_mul,pow_one];nlinarith
 | succ L T=>
  rw[sum_range_succ'];rw[eW,Nat.cast_one,one_mul,pow_one];have V :∑k∈range (L+1),(aS (k+1):ℝ)*x^(k+2)<=(∑i∈range (L+1),(aS i:ℝ)*x^(i+1))*(∑j∈range (L+1),(aS j:ℝ)*x^(j+1)):=by
   rw[sum_mul_sum];let f:ℕ×ℕ->ℝ:=fun p=>
    ((aS p.1:ℝ)*x^(p.1+1))*((aS p.2:ℝ)*x^(p.2+1))
   have B :∑k∈range (L+1),(aS (k+1):ℝ)*x^(k+2)=∑k∈range (L+1),∑i∈range (k+1),f (i,k-i):=by refine sum_congr rfl fun k _=>?_;rw[g6,Nat.cast_sum,sum_mul];refine sum_congr rfl fun i hi=>?_;have a4:i<=k:=Nat.lt_succ_iff.mp (bq.mp hi);simp only[f,Nat.cast_mul];have N:x^(k+2)=x^(i+1)*x^(k-i+1):=(by rw[←pow_add];congr 1;omega);rw[N];ring
   rw[B];rw[sum_sigma' (range (L+1)) (fun k=>range (k+1)) (fun k i=>f (i,k-i))];have K:((range (L+1)).sigma fun k=>range (k+1)).image (fun s=>(s.2,s.1-s.2))⊆range (L+1)×ˢFinset.range (L+1):=(by intro p X;obtain⟨⟨k,i⟩,U,rfl⟩:=an X;simp only[mem_sigma,bq] at U;exact mem_product.mpr ⟨bq.mpr (by dsimp;omega),bq.mpr (by dsimp;omega)⟩);have E:Set.InjOn (fun s:Σ _:ℕ,ℕ=>(s.2,s.1-s.2)) ↑((range (L+1)).sigma fun k=>range (k+1)):=by intro s₁ h₁ s₂ h₂ C;simp only[mem_coe,mem_sigma,bq] at h₁ h₂;have H:s₁.2=s₂.2:=af Prod.fst C;have G:s₁.1-s₁.2=s₂.1-s₂.2:=af Prod.snd C;cases s₁;cases s₂;dsimp at h₁ h₂ H G;congr 1;omega
   have A :∑s∈(range (L+1)).sigma (fun k=>range (k+1)),f (s.2,s.1-s.2)=∑p∈((range (L+1)).sigma (fun k=>range (k+1))).image (fun s=>(s.2,s.1-s.2)),f p:=(by rw[sum_image E]);rw[A];have e :∑i∈range (L+1),∑j∈range (L+1),(aS i:ℝ)*x^(i+1)*((aS j:ℝ)*x^(j+1))=∑p∈range (L+1)×ˢFinset.range (L+1),f p:=(sum_product' (range (L+1)) (range (L+1)) (fun i j=>f (i,j))).symm;rw[e];exact sum_le_sum_of_subset_of_nonneg K fun p _ _=>by positivity
  have Z :(∑i∈range (L+1),(aS i:ℝ)*x^(i+1))*(∑j∈range (L+1),(aS j:ℝ)*x^(j+1))<=a*a:=mul_le_mul T T (sum_nonneg fun _ _=>by positivity) D
  have a5:x+a*a=a:=by dsimp[x];ring
  linarith
def aM:ℕ->ℕ->ℕ
 | 0,0=>1
 | 0,_+1=>0
 | k+1,g=>∑j∈range g,aS j*aM k (g-1-j)
lemma g8:∀k g:ℕ,g < k->aM k g=0
 | 0,_,h=>by omega
 | k+1,g,h=>by
  rw[aM]
  apply sum_eq_zero;intro j e
  have:=bq.mp e
  rw[g8 k (g-1-j) (by omega),mul_zero]
lemma g9:∀k:ℕ,aM k k=1
 | 0=>rfl
 | k+1=>by
  rw[aM,sum_range_succ']
  simp only[eW,one_mul,Nat.add_sub_cancel,Nat.sub_zero,g9 k]
  have h0:∑j∈range k,aS (j+1)*aM k (k-(j+1))=0:=by
   apply sum_eq_zero;intro j e
   have:=bq.mp e
   rw[g8 k (k-(j+1)) (by omega),mul_zero]
  rw[h0,zero_add]
lemma jI (m:ℕ):aM 1 (m+1)=aS m:=by
 rw[aM,sum_eq_single m]
 . simp[aM]
 . intro j e i;have:=bq.mp e;cases h:m+1-1-j with
   | zero=>omega
   | succ d=>simp[aM]
 . intro h;exfalso;exact h (bq.mpr (by omega))
lemma jJ (k g:ℕ) (E:1<=g) :aM (k+1) g=aM k (g-1)+aM (k+2) g:=by
 obtain⟨m,rfl⟩:=Nat.exists_eq_add_of_le' E;rw[aM,sum_range_succ'];simp only[eW,one_mul,Nat.add_sub_cancel,Nat.sub_zero];rw[add_comm];congr 1;have B:aM (k+2) (m+1)=∑a∈range (m+1),aS a*∑b∈range (m-a),aS b*aM k (m-a-1-b):=by rw[aM];refine sum_congr rfl fun a _=>?_;rw[aM];rfl
 rw[B];have A :∑j∈range m,aS (j+1)*aM k (m-(j+1))=∑j∈range m,∑a∈range (j+1),aS a*(aS (j-a)*aM k (m-1-j)):=by refine sum_congr rfl fun j _=>?_;rw[g6,sum_mul];refine sum_congr rfl fun a _=>?_;rw[show m-(j+1)=m-1-j by omega,mul_assoc]
 rw[A,sum_sigma' (range m) (fun j=>range (j+1)) (fun j a=>aS a*(aS (j-a)*aM k (m-1-j)))];rw[sum_range_succ,Nat.sub_self,range_zero,sum_empty,mul_zero,add_zero];have e :∑a∈range m,aS a*∑b∈range (m-a),aS b*aM k (m-a-1-b)=∑a∈range m,∑b∈range (m-a),aS a*(aS b*aM k (m-a-1-b)):=by refine sum_congr rfl fun a _=>mul_sum _ _ _
 rw[e,sum_sigma' (range m) (fun a=>range (m-a)) (fun a b=>aS a*(aS b*aM k (m-a-1-b)))];refine sum_bij (fun s _=>⟨s.2,s.1-s.2⟩) ?_ ?_ ?_ ?_
 . intro ⟨j,a⟩ h;simp only[mem_sigma,bq] at h ⊢;omega
 . intro ⟨D,a₁⟩ h₁ ⟨C,a₂⟩ h₂ i;simp only[mem_sigma,bq] at h₁ h₂;have ha:a₁=a₂:=af Sigma.fst i;subst ha;have hb:D-a₁=C-a₁:=(by simpa using af Sigma.snd i);congr 1;omega
 . intro ⟨a,b⟩ h;simp only[mem_sigma,bq] at h;exact⟨⟨a+b,a⟩,by simp only[mem_sigma,bq];omega,by simp⟩
 . intro ⟨j,a⟩ h;simp only[mem_sigma,bq] at h;congr 3;dsimp;omega
lemma ga:∀n r:ℕ,(n+1)*choose n r=(r+1)*choose (n+1) (r+1)
 | 0,0=>by simp
 | 0,r+1=>by simp[Nat.choose_eq_zero_of_lt (by omega:1 < r+2)]
 | n+1,0=>by simp
 | n+1,r+1=>by
  rw[Nat.choose_succ_succ (n+1) (r+1),Nat.choose_succ_succ n r]
  have h1:=ga n r
  have h2:=ga n (r+1)
  have h3:=Nat.choose_succ_succ n r
  simp only[Nat.succ_eq_add_one] at h3 ⊢
  calc (n+1+1)*(n.choose r+n.choose (r+1))
    =(n+1)*n.choose r+(n+1)*n.choose (r+1)+(n.choose r+n.choose (r+1)):=by ring
    _=(r+1)*(n+1).choose (r+1)+(r+1+1)*(n+1).choose (r+1+1)+(n+1).choose (r+1):=by rw[h1,h2,←h3]
    _=(r+1+1)*(n.choose r+n.choose (r+1)+(n+1).choose (r+1+1)):=by rw[←h3];ring
lemma gb (n r:ℕ) (e:1<=n) (hr:1<=r) :n*choose (n-1) (r-1)=r*choose n r:=by obtain⟨A,rfl⟩:=Nat.exists_eq_add_of_le' e;obtain⟨i,rfl⟩:=Nat.exists_eq_add_of_le' hr;exact ga A i
lemma hD (n r:ℕ) (B:1<=n) (A:r<=n) :n*choose (n-1) r=(n-r)*choose n r:=by
 by_cases h0:r=n
 . subst h0;rw[Nat.sub_self,zero_mul,Nat.choose_eq_zero_of_lt (by omega:r-1 < r),mul_zero]
 . have i:choose (n-1) r=choose (n-1) (n-1-r):=(Nat.choose_symm (by omega)).symm;have e:choose n r=choose n (n-r):=(Nat.choose_symm A).symm;rw[i,e];have h1:=gb n (n-r) B (by omega);rwa[show n-r-1=n-1-r by omega] at h1
lemma hE :∀N k g:ℕ,2*g-k=N->1<=k->k<=g->(2*g-k)*aM k g=k*choose (2*g-k) (g-k):=by
 intro N;induction N using Nat.strongRecOn with
 | ind N H=>
  intro k g hN hk Z;by_cases B:k=g
  . subst B;rw[g9,Nat.sub_self,Nat.choose_zero_right,mul_one,mul_one];omega
  . have e:=jJ (k-1) g (by omega);rw[show k-1+1=k by omega,show k-1+2=k+1 by omega] at e
    have i:=H (2*g-(k+1)) (by omega) (k+1) g rfl (by omega) (by omega);by_cases T:k=1
    . subst T;have Q:aM 0 (g-1)=0:=by
       cases h:g-1 with
       | zero=>omega
       | succ _=>rfl
      rw[Q,zero_add] at e;rw[e];apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*g-2 by omega)
      have h1:(2*g-2)*((2*g-1)*aM 2 g)=(2*g-1)*(2*choose (2*g-2) (g-2)):=(by rw[←mul_assoc,mul_comm (2*g-2) (2*g-1),mul_assoc,i]);rw[h1];have D:=gb (2*g-1) (g-1) (by omega) (by omega);rw[show 2*g-1-1=2*g-2 by omega,show g-1-1=g-2 by omega] at D
      have:(2*g-2)*(1*choose (2*g-1) (g-1))=2*((g-1)*choose (2*g-1) (g-1)):=(by rw[one_mul,show 2*g-2=2*(g-1) by omega,mul_assoc]);rw[this,←D];ring
    . have A:=H (2*(g-1)-(k-1)) (by omega) (k-1) (g-1) rfl (by omega) (by omega);rw[show 2*(g-1)-(k-1)=2*g-k-1 by omega,show g-1-(k-1)=g-k by omega] at A
      rw[show 2*g-(k+1)=2*g-k-1 by omega,show g-(k+1)=g-k-1 by omega] at i
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*g-k-1 by omega)
      have hl:(2*g-k-1)*((2*g-k)*aM k g)=(2*g-k)*((k-1)*choose (2*g-k-1) (g-k))+(2*g-k)*((k+1)*choose (2*g-k-1) (g-k-1)):=(by rw[e,mul_add,mul_add];have U:(2*g-k-1)*((2*g-k)*aM (k-1) (g-1))=(2*g-k)*((2*g-k-1)*aM (k-1) (g-1)):=(by ring);have V:(2*g-k-1)*((2*g-k)*aM (k+1) g)=(2*g-k)*((2*g-k-1)*aM (k+1) g):=(by ring);rw[U,V,A,i]);rw[hl];have C:=hD (2*g-k) (g-k) (by omega) (by omega);have L:=gb (2*g-k) (g-k) (by omega) (by omega);rw[show 2*g-k-(g-k)=g by omega] at C
      have X:(2*g-k)*((k-1)*choose (2*g-k-1) (g-k))=(k-1)*(g*choose (2*g-k) (g-k)):=(by rw[←C];ring);have Y:(2*g-k)*((k+1)*choose (2*g-k-1) (g-k-1))=(k+1)*((g-k)*choose (2*g-k) (g-k)):=(by rw[←L];ring);rw[X,Y];have E:(k-1)*g+(k+1)*(g-k)=(2*g-k-1)*k:=by have hk1':1<=k:=(by omega);have hkg':k<=g:=(by omega);have K:k+1<=2*g:=(by omega);zify [hk1',hkg',K];have G:((2*g-k-1:ℕ):ℤ)=2*(g:ℤ)-(k:ℤ)-1:=(by omega);rw[G];ring
      calc (k-1)*(g*choose (2*g-k) (g-k))+
        (k+1)*((g-k)*choose (2*g-k) (g-k))
        =((k-1)*g+(k+1)*(g-k))*choose (2*g-k) (g-k):=by ring
        _=((2*g-k-1)*k)*choose (2*g-k) (g-k):=by rw[E]
        _=(2*g-k-1)*(k*choose (2*g-k) (g-k)):=by ring
lemma jK (m:ℕ):(m+1)*aS m=choose (2*m) m:=by
 have hb:=hE (2*m+1) 1 (m+1) (by omega) aw (by omega);rw[jI,show 2*(m+1)-1=2*m+1 by omega,show m+1-1=m by omega,one_mul] at hb
 have e:=hD (2*m+1) m (by omega) (by omega);rw[show 2*m+1-1=2*m by omega,show 2*m+1-m=m+1 by omega] at e
 apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*m+1 by omega)
 calc (2*m+1)*((m+1)*aS m)
   =(m+1)*((2*m+1)*aS m):=by ring
   _=(m+1)*choose (2*m+1) m:=by rw[hb]
   _=(2*m+1)*choose (2*m) m:=e.symm
lemma fq (k g:ℕ) (hk:1<=k) (i:k<=g) :(aM k g:ℝ)=(k:ℝ)/((2*g-k:ℕ):ℝ)*(choose (2*g-k) (g-k):ℝ):=by
 have hR:((2*g-k:ℕ):ℝ)*(aM k g:ℝ)=(k:ℝ)*(choose (2*g-k) (g-k):ℝ):=by exact_mod_cast hE (2*g-k) k g rfl hk i
 have e:((2*g-k:ℕ):ℝ)≠0:=by exact_mod_cast (show 2*g-k≠0 by omega)
 field_simp[e];linarith
lemma jL (m:ℕ) :(aS m:ℝ)=(choose (2*m) m:ℝ)/((m+1:ℕ):ℝ):=by
 have hR:((m+1:ℕ):ℝ)*(aS m:ℝ)=(choose (2*m) m:ℝ):=by exact_mod_cast jK m
 have e:((m+1:ℕ):ℝ)≠0:=by positivity
 field_simp[e];linarith
lemma jM (k g:ℕ) :∑e∈(univ:bf (Fin k->Fin (g+1))).filter (fun e=>∑t:Fin k,((e t).val+1)=g),∏ t:Fin k,aS (e t).val=aM k g:=by
 induction k generalizing g with
 | zero=>cases g<;>simp[aM]
 | succ k H=>
  rw[aM];let S:=(univ:bf (Fin (k+1)->Fin (g+1))).filter
   (fun e=>∑t:Fin (k+1),((e t).val+1)=g)
  have A :∑e∈S,∏ t:Fin (k+1),aS (e t).val=∑j∈range g,∑e∈S.filter (fun e=>(e 0).val=j),aS j*∏ t:Fin k,aS (e t.succ).val:=by
   rw[←sum_fiberwise_of_maps_to (g:=fun e=>(e 0).val) (t:=range g)]
   . refine sum_congr rfl fun j _=>sum_congr rfl fun e i=>?_
     rw[Fin.prod_univ_succ,(ar i).2]
   . intro e i;have C:=(ar i).2;rw[Fin.sum_univ_succ] at C;exact bq.mpr (by omega)
  rw[A];refine sum_congr rfl fun j K=>?_;have Q:j < g:=bq.mp K;rw[←mul_sum];congr 1;rw[←H (g-1-j)];refine sum_bij (fun e i=>fun t:Fin k=>
    ⟨(e t.succ).val,by
     have h1:=(ar (ar i).1).2;have h2:=(ar i).2;rw[Fin.sum_univ_succ] at h1;have L:(e t.succ).val+1<=∑u:Fin k,((e u.succ).val+1):=single_le_sum (f:=fun u:Fin k=>(e u.succ).val+1) (fun _ _=>Nat.zero_le _) (bp t);omega⟩)
   ?_ ?_ ?_ ?_
  . intro e i;have h1:=(ar (ar i).1).2;have h2:=(ar i).2;rw[Fin.sum_univ_succ] at h1;exact bd ⟨bp _,by dsimp;omega⟩
  . intro E h₁ G h₂ D;have h10:=(ar h₁).2;have T:=(ar h₂).2;funext t;refine Fin.cases (ad (by omega)) (fun u=>ad (af (fun f=>(f u).val) D)) t
  . intro tail B;have N:=(ar B).2;refine⟨Fin.cons ⟨j,by omega⟩ (fun u=>⟨(tail u).val,by have:=(tail u).isLt;omega⟩),?_,?_⟩
    . refine bd ⟨bd ⟨bp _,?_⟩,by simp⟩
      rw[Fin.sum_univ_succ];simp only[Fin.cons_zero,Fin.cons_succ];omega
    . funext u;ext;simp
  . intro _ _;rfl
lemma fr {k M:ℕ} {a:ℝ} (D:0 < a) (C:a < 1) :(aM k M:ℝ)<=a^k*((a*(1-a))^M)⁻¹:=by
 set x:ℝ:=a*(1-a);have B:0 < x:=mul_pos D (sub_pos.mpr C);rw[le_mul_inv_iff₀ (pow_pos B M),←jM k M,Nat.cast_sum,sum_mul];let S:=(univ:bf (Fin k->Fin (M+1))).filter
  (fun e=>∑t:Fin k,((e t).val+1)=M)
 have E :∑e∈S,(∏ t:Fin k,aS (e t).val:ℕ)*x^M=∑e∈S,∏ t:Fin k,((aS (e t).val:ℝ)*x^((e t).val+1)):=by
  refine sum_congr rfl fun e K=>?_;have G:x^M=∏ t:Fin k,x^((e t).val+1):=by rw[prod_pow_eq_pow_sum,(ar K).2]
  rw[Nat.cast_prod,G,←prod_mul_distrib]
 rw[E];have i :∑e∈S,∏ t:Fin k,((aS (e t).val:ℝ)*x^((e t).val+1))<=∑e:Fin k->Fin (M+1),∏ t:Fin k,((aS (e t).val:ℝ)*x^((e t).val+1)):=sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _=>prod_nonneg fun _ _=>by positivity
 have A :∑e:Fin k->Fin (M+1),∏ t:Fin k,((aS (e t).val:ℝ)*x^((e t).val+1))=(∑j∈range (M+1),(aS j:ℝ)*x^(j+1))^k:=by
  have H:=Fintype.prod_sum (fun (_:Fin k) (j:Fin (M+1))=>
   (aS j.val:ℝ)*x^(j.val+1))
  rw[←H];simp only[prod_const,card_univ,Fintype.card_fin];congr 1;exact Fin.sum_univ_eq_sum_range (fun j=>(aS j:ℝ)*x^(j+1)) (M+1)
 calc ∑e∈S,∏ t:Fin k,((aS (e t).val:ℝ)*x^((e t).val+1))
   <=(∑j∈range (M+1),(aS j:ℝ)*x^(j+1))^k:=A▸i
   _<=a^k:=pow_le_pow_left₀ (sum_nonneg fun _ _=>by positivity) (jH M D.le C.le) k
def bj {n:ℕ} (x y:Fin n):aK n:=if x.val<=y.val then (x,y) else (y,x)
lemma hG {N n:ℕ} {φ:Fin N->Fin n} (e:cu φ) (x y:Fin N) :J φ (bj x y)=bj (φ x) (φ y):=by
 unfold bj;split_ifs with h1 h2 h2
 . rfl
 . exfalso;exact h2 (bb.mp (e (bb.mpr h1)))
 . have i:(φ x).val=(φ y).val:=by
    have:(φ y).val<=(φ x).val:=bb.mp (e (bb.mpr (by omega)));omega
   simp[J,ad i]
 . rfl
lemma jN :∀j:ℕ,∀{n:ℕ} (hn:3<=n) (a b H:Fin (n+j)) (K:IsDiag (n+j) (a,b)) (hj:b.val-a.val=j+1) (hH:H.val < a.val\/b.val < H.val) (R U:Tri (n+j)) (b4:(a,b)∈U.1) (B:∀w:Fin (n+j),a.val < w.val->w.val < b.val->bj H w∈R.1/\(∀d∈R.1,(d.1=w\/d.2=w)↔d=bj H w)),(assoc (n+j)).dist R U=j+(assoc n).dist (O (by omega) (aG a b (bB K) R)) (O (by omega) (aG a b (bB K) U)):=by
 intro j;induction j with
 | zero=>intro n _ a b _ K hj;exfalso;have h1:a.val+2<=b.val:=K.1;omega
 | succ j ih=>
  intro n hn a b H K hj hH R U b4 B;have e0:a.val+2<=b.val:=K.1;obtain⟨w,g1,g2,e5,e3,d4⟩:=fT U e0 (ab K) (fun e he=>U.2.2.1 (a,b) b4 e he);let k:Fin (n+j):=⟨w.val-1,by have:=b.isLt;omega⟩
  have hk:k.val+1 < n+j:=by simp only[k];have:=b.isLt;omega
  have hear':(⟨k.val,by omega⟩,⟨k.val+2,by omega⟩)∈U.1:=by
   convert d4 using 1
   exact al (ad (by simp only[k])) (ad (by simp only[k];omega))
  obtain⟨b7,L⟩:=B w e5 e3;have Y:∀d∈R.1,(d.1.val=k.val+1\/d.2.val=k.val+1)↔d=bj H w:=by intro d hdR;have e6:k.val+1=w.val:=(by simp only[k];omega);simpa[Fin.ext_iff,e6] using L d hdR
  have cs:=ei (by omega) k hk R U hear' (bj H w) b7 Y (ci (by omega) _ _);have a4:(assoc (n+j+1)).dist R U=(assoc (n+j)).dist (aN (n+j) k R) (aN (n+j) k U)+1:=cs.2;cases j with
  | zero=>
   have fc:k.val=a.val:=(by simp only[k];omega);have b0:∀x:Fin (n+1),(aO n k x).val=(bA a b (bB K) x).val:=by intro x;rw[aR,bm];split_ifs<;>omega
   have Q:∀(T:Tri (n+1)),aN n k T=O (by omega) (aG a b (bB K) T):=fun T=>by
    apply aV;intro d hmem;obtain⟨⟨e,c3,D⟩,a5⟩:=by simpa only[aN,push,bO,bD,bc] using hmem
    have bz:∀{p q} (C:p=q) (X:Tri p) (x:aK q),x∈(O C X).1↔(Fin.cast C.symm x.1,Fin.cast C.symm x.2)∈X.1:=fun C X x=>by subst C;rfl
    rw[bz];refine bd ⟨aL ⟨e,c3,?_⟩,?_⟩
    . have h1:=aB D;have h2:=aC D;simp only[J,b0] at h1 h2;exact al (ad h1) (ad h2)
    . exact⟨by have:=a5.1;dsimp at this ⊢;omega,fun⟨h0',hl'⟩=>a5.2 ⟨by dsimp at h0' ⊢;omega,by dsimp at hl' ⊢;omega⟩⟩
   change (assoc (n+0+1)).dist R U=_;rw[a4];change (assoc n).dist (aN n k R) (aN n k U)+1=_;rw[Q R,Q U];omega
  | succ i=>
   let a':Fin (n+(i+1)):=aO (n+(i+1)) k a;let b':Fin (n+(i+1)):=aO (n+(i+1)) k b;let H':Fin (n+(i+1)):=aO (n+(i+1)) k H;have d5:a'.val=a.val:=(by simp only[a',aR,k];rw[ao (by omega)]);have d6:b'.val=b.val-1:=(by simp only[b',aR,k];rw[aj (by omega)]);have b6:H'.val < a'.val\/b'.val < H'.val:=by simp only[H',aR,k];rcases hH with h|h<;>split_ifs<;>omega
   have hd':IsDiag (n+(i+1)) (a',b'):=by
    refine⟨by dsimp;omega,?_⟩
    rintro⟨h0,hl⟩;apply K.2;dsimp at h0 hl;exact⟨by omega,by omega⟩
   have habU':(a',b')∈(aN (n+(i+1)) k U).1:=bd ⟨aL ⟨(a,b),b4,rfl⟩,hd'⟩;have hR_spokes':∀A:Fin (n+(i+1)),a'.val < A.val->A.val < b'.val->bj H' A∈(aN (n+(i+1)) k R).1/\(∀d∈(aN (n+(i+1)) k R).1,(d.1=A\/d.2=A)↔d=bj H' A):=by
    intro A f2 f3;let N:Fin (n+(i+1)+1):=cn (n+(i+1)) k A;have E:N.val=if A.val<=k.val then A.val else A.val+1:=dD _ _ _;have d2:a.val < N.val:=by rw[E];split_ifs<;>omega
    have d1:N.val < b.val:=by rw[E];split_ifs<;>omega
    obtain⟨bs,b5⟩:=B N d2 d1;have V:J (aO (n+(i+1)) k) (bj H N)=bj H' A:=(by rw[hG (dv _ _)];simp only[H',N,gT]);have a7:IsDiag (n+(i+1)) (bj H' A):=by
     unfold bj;split_ifs with g0
     . refine⟨by dsimp;omega,?_⟩
       rintro⟨h0,hl⟩;dsimp at h0 hl;have:=b'.isLt;omega
     . refine⟨by dsimp;omega,?_⟩
       rintro⟨h0,hl⟩;dsimp at h0 hl;have:=b'.isLt;omega
    refine⟨bd ⟨aL ⟨bj H N,bs,V⟩,a7⟩,?_⟩
    intro d a6;simp only[aN,push,bO,bD,bc] at a6;obtain⟨⟨e,d3,rfl⟩,_⟩:=a6;constructor
    . intro ht;have c0:∀x:Fin (n+(i+1)+1),aO (n+(i+1)) k x=A->x=N\/x=w:=by
       intro x hx;have c2:(aO (n+(i+1)) k x).val=A.val:=af Fin.val hx;rw[aR] at c2;by_cases e4:x.val=w.val
       . exact ac (ad e4)
       . left;apply ad;rw[E];simp only[k] at c2 ⊢;split_ifs at c2 ⊢<;>omega
      have b3:(e.1=N\/e.2=N)\/(e.1=w\/e.2=w):=by
       rcases ht with h1|h2
       . rcases c0 e.1 h1 with h|h
         . exact ab (ab h)
         . exact ac (ab h)
       . rcases c0 e.2 h2 with h|h
         . exact ab (ac h)
         . exact ac (ac h)
      rcases b3 with h0|hw'
      . rw[(b5 e d3).mp h0,V]
      . have D:=(L e d3).mp hw';rw[D,hG (dv _ _)];have e1:aO (n+(i+1)) k w=A:=by
         rw[D] at ht;have c1:aO (n+(i+1)) k H=A\/aO (n+(i+1)) k w=A:=by simp only[J,bj] at ht;split_ifs at ht<;>tauto
         rcases c1 with d0|hw_eq
         . exfalso;have:H'.val=A.val:=af Fin.val d0;omega
         . exact hw_eq
        rw[e1]
    . intro D;rw[D];unfold bj;split_ifs<;>simp
   have f1:=ih hn a' b' H' hd' (by omega) b6 (aN (n+(i+1)) k R) (aN (n+(i+1)) k U) habU' hR_spokes';have G:∀T:Tri (n+(i+1)+1),O (by omega:n+(i+1)-(b'.val-a'.val)+1=n) (aG a' b' (bB hd') (aN (n+(i+1)) k T))=O (by omega:n+(i+1)+1-(b.val-a.val)+1=n) (aG a b (bB K) T):=fun T=>by
    have Z:∀x:Fin (n+(i+1)+1),(bA a' b' (bB hd') (aO (n+(i+1)) k x)).val=(bA a b (bB K) x).val:=by intro x;simp only[bm,aR,k];split_ifs<;>omega
    apply aV;intro d hmem;have bz:∀{p q} (C:p=q) (X:Tri p) (x:aK q),x∈(O C X).1↔(Fin.cast C.symm x.1,Fin.cast C.symm x.2)∈X.1:=fun C X x=>by subst C;rfl
    have e2:=gQ (ψ:=aO (n+(i+1)) k) (f7 a' b' (bB hd')) (f8 a' b' (bB hd')) T.1;rw[bz] at hmem ⊢;change _∈bO (bA a' b' (bB hd')) (bO (aO (n+(i+1)) k) T.1) at hmem;rw[e2] at hmem;obtain⟨⟨e,c3,D⟩,a5⟩:=by simpa only[bO,bD,bc] using hmem
    refine bd ⟨aL ⟨e,c3,?_⟩,?_⟩
    . have h1:=aB D;have h2:=aC D;simp only[J,Function.comp_apply,Z] at h1 h2;exact al (ad h1) (ad h2)
    . refine⟨by have:=a5.1;simp only[cR] at this ⊢;omega,?_⟩
      rintro⟨h0,hl⟩;simp only[cR] at h0 hl;exact a5.2 ⟨by simp only[cR];omega,by simp only[cR];omega⟩
   change (assoc (n+(i+1)+1)).dist R U=_;rw[a4,f1,G R,G U];omega
def o (m0 m1 m2 m3:ℕ):ℕ:=m0+m1+m2+m3+4
def eD (m0 m1 m2 m3:ℕ) (d:Fin (o m0 m1 m2 m3)×Fin (o m0 m1 m2 m3)):Prop:=IsDiag (o m0 m1 m2 m3) d/\((d.1.val=0/\(d.2.val<=m0+1\/d.2.val=m0+m1+2\/m0+m1+m2+3<=d.2.val))\/(d.2.val=m0+m1+2/\m0+1<=d.1.val)\/(d.1.val=m0+m1+2/\d.2.val<=m0+m1+m2+3))
instance decidableIsAltRootDiag (m0 m1 m2 m3:ℕ) (d:Fin (o m0 m1 m2 m3)×Fin (o m0 m1 m2 m3)) :Decidable (eD m0 m1 m2 m3 d):=by unfold eD;infer_instance
def am (m0 m1 m2 m3:ℕ):Tri (o m0 m1 m2 m3):=⟨univ.filter (eD m0 m1 m2 m3),by
  refine⟨fun d hd=>(ar hd).2.1,?_,?_⟩
  . intro d₁ h₁ d₂ h₂ hcr;have p₁:=(ar h₁).2;have p₂:=(ar h₂).2;have h1:=p₁.1.1;have h2:=p₂.1.1;rcases hcr with ⟨c1,c2,c3⟩|⟨c1,c2,c3⟩<;>
    simp only[au] at c1 c2 c3<;>
    rcases p₁.2 with ⟨a1,b1|b1|b1⟩|⟨a1,b1⟩|⟨a1,b1⟩<;>
    rcases p₂.2 with ⟨a2,b2|b2|b2⟩|⟨a2,b2⟩|⟨a2,b2⟩<;>omega
  . intro d hdd hnot;have h1:=hdd.1;have h2:=hdd.2;have hlt2:d.2.val < m0+m1+m2+m3+4:=d.2.isLt;have hfail:¬((d.1.val=0/\(d.2.val<=m0+1\/d.2.val=m0+m1+2\/m0+m1+m2+3<=d.2.val))\/(d.2.val=m0+m1+2/\m0+1<=d.1.val)\/(d.1.val=m0+m1+2/\d.2.val<=m0+m1+m2+3)):=fun hp=>hnot (bd ⟨bp _,hdd,hp⟩)
    have mkCross:∀(x y:ℕ) (hx:x < o m0 m1 m2 m3) (hy:y < o m0 m1 m2 m3),x+2<=y->¬(x=0/\y+1=o m0 m1 m2 m3)->((x=0/\(y<=m0+1\/y=m0+m1+2\/m0+m1+m2+3<=y))\/(y=m0+m1+2/\m0+1<=x)\/(x=m0+m1+2/\y<=m0+m1+m2+3))->((d.1.val < x/\x < d.2.val/\d.2.val < y)\/(x < d.1.val/\d.1.val < y/\y < d.2.val))->∃e∈univ.filter (eD m0 m1 m2 m3),Crosses d e:=by
     intro x y hx hy A i hp hcr;refine⟨(⟨x,hx⟩,⟨y,hy⟩),bd ⟨bp _,⟨A,i⟩,hp⟩,?_⟩;rcases hcr with ⟨c1,c2,c3⟩|⟨c1,c2,c3⟩
     . exact ab ⟨au.mpr c1,au.mpr c2,au.mpr c3⟩
     . exact ac ⟨au.mpr c1,au.mpr c2,au.mpr c3⟩
    unfold o at h2;by_cases B:0 < d.1.val/\d.1.val < m0+m1+2/\m0+m1+2 < d.2.val
    . exact mkCross 0 (m0+m1+2) (by unfold o;omega) (by unfold o;omega)
       (by omega) (by unfold o;omega) (ab ⟨rfl,ac (ab rfl)⟩) (ac B)
    . by_cases D:d.1.val=0
      . by_cases C:d.2.val < m0+m1+2
        . exact mkCross (m0+1) (m0+m1+2) (by unfold o;omega) (by unfold o;omega)
           (by omega) (by unfold o;omega) (ac (ab ⟨rfl,aw⟩)) (ab (by omega))
        . exact mkCross (m0+m1+2) (m0+m1+m2+3) (by unfold o;omega) (by unfold o;omega)
           (by omega) (by unfold o;omega) (ac (ac ⟨rfl,aw⟩)) (ab (by omega))
      . by_cases K:d.2.val<=m0+1
        . exact mkCross 0 (d.1.val+1) (by unfold o;omega) (by unfold o;omega)
           (by omega) (by unfold o;omega) (ab ⟨rfl,ab (by omega)⟩) (ac (by omega))
        . by_cases L:d.1.val < m0+1/\d.2.val<=m0+m1+2
          . exact mkCross 0 (m0+1) (by unfold o;omega) (by unfold o;omega)
             (by omega) (by unfold o;omega) (ab ⟨rfl,ab aw⟩) (ac (by omega))
          . by_cases H:d.2.val < m0+m1+2
            . exact mkCross (d.1.val+1) (m0+m1+2) (by unfold o;omega) (by unfold o;omega)
               (by omega) (by unfold o;omega) (ac (ab ⟨rfl,by omega⟩)) (ab (by omega))
            . by_cases N:d.1.val=m0+m1+2
              . exact mkCross 0 (m0+m1+m2+3) (by unfold o;omega) (by unfold o;omega)
                 (by omega) (by unfold o;omega) (ab ⟨rfl,ac (ac aw)⟩) (ac (by omega))
              . by_cases G:d.2.val<=m0+m1+m2+3
                . exact mkCross (m0+m1+2) (d.1.val+1) (by unfold o;omega) (by unfold o;omega)
                   (by omega) (by unfold o;omega) (ac (ac ⟨rfl,by omega⟩)) (ac (by omega))
                . by_cases E:d.1.val < m0+m1+m2+3
                  . exact mkCross (m0+m1+2) (m0+m1+m2+3) (by unfold o;omega) (by unfold o;omega)
                     (by omega) (by unfold o;omega) (ac (ac ⟨rfl,aw⟩)) (ac (by omega))
                  . exact mkCross 0 (d.1.val+1) (by unfold o;omega) (by unfold o;omega)
                     (by omega) (by unfold o;omega) (ab ⟨rfl,ac (ac (by omega))⟩) (ac (by omega))⟩
lemma jO {m0 m1 m2 m3:ℕ} (w:Fin (o m0 m1 m2 m3)) (E:1 < w.val) (G:w.val<=m0) :
 let e:Fin (o m0 m1 m2 m3):=⟨0,by unfold o;omega⟩
 bj e w∈(am m0 m1 m2 m3).1/\∀d∈(am m0 m1 m2 m3).1,(d.1=w\/d.2=w)↔d=bj e w:=by
 intro e;have B:bj e w=(e,w):=by unfold bj;rw[ao (Nat.zero_le _)]
 rw[B];refine⟨bd ⟨bp _,⟨by dsimp only[e];omega,by rintro⟨_,hl⟩;dsimp only[e,o] at hl;omega⟩,ab ⟨rfl,ab (by dsimp;omega)⟩⟩,?_⟩
 intro d D;have i:=(ar D).2;have C:=i.1.1;constructor
 . rintro (rfl|rfl)
   . exfalso;rcases i.2 with ⟨a,_⟩|⟨a,b⟩|⟨a,_⟩<;>omega
   . rcases i.2 with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩
     . exact al (ad a) rfl
     . omega
     . omega
 . intro A;right;exact af Prod.snd A
lemma jP {m0 m1 m2 m3:ℕ} (w:Fin (o m0 m1 m2 m3)) (E:m0+2<=w.val) (G:w.val < m0+m1+1) :
 let e:Fin (o m0 m1 m2 m3):=⟨m0+m1+2,by unfold o;omega⟩
 bj e w∈(am m0 m1 m2 m3).1/\∀d∈(am m0 m1 m2 m3).1,(d.1=w\/d.2=w)↔d=bj e w:=by
 intro e;have B:bj e w=(w,e):=by unfold bj;rw[aj (by dsimp[e];omega)]
 rw[B];refine⟨bd ⟨bp _,⟨by dsimp only[e];omega,by rintro⟨h0,_⟩;dsimp only at h0;omega⟩,ac (ab ⟨rfl,by dsimp;omega⟩)⟩,?_⟩
 intro d D;have i:=(ar D).2;have C:=i.1.1;constructor
 . rintro (rfl|rfl)
   . rcases i.2 with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩
     . omega
     . exact al rfl (ad a)
     . omega
   . exfalso;rcases i.2 with ⟨_,b|b|b⟩|⟨a,_⟩|⟨a,_⟩<;>omega
 . intro A;left;exact af Prod.fst A
lemma jQ {m0 m1 m2 m3:ℕ} (w:Fin (o m0 m1 m2 m3)) (E:m0+m1+3 < w.val) (G:w.val<=m0+m1+m2+2) :
 let e:Fin (o m0 m1 m2 m3):=⟨m0+m1+2,by unfold o;omega⟩
 bj e w∈(am m0 m1 m2 m3).1/\∀d∈(am m0 m1 m2 m3).1,(d.1=w\/d.2=w)↔d=bj e w:=by
 intro e;have B:bj e w=(e,w):=by unfold bj;rw[ao (by dsimp[e];omega)]
 rw[B];refine⟨bd ⟨bp _,⟨by dsimp only[e];omega,by rintro⟨h0,_⟩;dsimp only[e] at h0;omega⟩,ac (ac ⟨rfl,by dsimp;omega⟩)⟩,?_⟩
 intro d D;have i:=(ar D).2;have C:=i.1.1;constructor
 . rintro (rfl|rfl)
   . exfalso;rcases i.2 with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩<;>omega
   . rcases i.2 with ⟨_,b|b|b⟩|⟨a,_⟩|⟨a,_⟩
     . omega
     . omega
     . omega
     . omega
     . exact al (ad a) rfl
 . intro A;right;exact af Prod.snd A
lemma jR {m0 m1 m2 m3:ℕ} (w:Fin (o m0 m1 m2 m3)) (E:m0+m1+m2+4<=w.val) (G:w.val < m0+m1+m2+m3+3) :
 let e:Fin (o m0 m1 m2 m3):=⟨0,by unfold o;omega⟩
 bj e w∈(am m0 m1 m2 m3).1/\∀d∈(am m0 m1 m2 m3).1,(d.1=w\/d.2=w)↔d=bj e w:=by
 intro e;have B:bj e w=(e,w):=by unfold bj;rw[ao (Nat.zero_le _)]
 rw[B];refine⟨bd ⟨bp _,⟨by dsimp only[e];omega,by rintro⟨_,hl⟩;dsimp only[e,o] at hl;omega⟩,ab ⟨rfl,ac (ac (by dsimp;omega))⟩⟩,?_⟩
 intro d D;have i:=(ar D).2;have C:=i.1.1;constructor
 . rintro (rfl|rfl)
   . exfalso;rcases i.2 with ⟨a,_⟩|⟨a,_⟩|⟨a,b⟩<;>omega
   . rcases i.2 with ⟨a,_⟩|⟨a,_⟩|⟨a,b⟩
     . exact al (ad a) rfl
     . omega
     . omega
 . intro A;right;exact af Prod.snd A
def cW {n:ℕ} (i:Fin n):Fin n:=if h:i.val=0 then ⟨0,lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ else ⟨n-i.val,by have:=i.isLt;omega⟩
lemma eE {n:ℕ} (i:Fin n) :(cW i).val=if i.val=0 then 0 else n-i.val:=by unfold cW;split_ifs<;>rfl
lemma hI {n:ℕ} (i:Fin n):cW (cW i)=i:=by ext;simp only[eE];have:=i.isLt;split_ifs<;>omega
def bH {n:ℕ} (d:aK n):aK n:=bu (cW d.1) (cW d.2)
lemma ep {n:ℕ} {d:aK n} (h0:d.1.val=0) (h12:d.1.val < d.2.val) :(bH d).1.val=0/\(bH d).2.val=n-d.2.val:=by
 have hlt:=d.2.isLt;have A:(cW d.1).val=0:=by rw[eE,ao h0]
 have i:(cW d.2).val=n-d.2.val:=by rw[eE,aj (by omega)]
 have e:cW d.1<=cW d.2:=bb.mpr (by omega);unfold bH bu;rw[ao e];exact⟨A,i⟩
lemma d7 {n:ℕ} {d:aK n} (h0:0 < d.1.val) (h12:d.1.val < d.2.val) :(bH d).1.val=n-d.2.val/\(bH d).2.val=n-d.1.val:=by
 have hlt:=d.2.isLt;have A:(cW d.1).val=n-d.1.val:=by rw[eE,aj (by omega)]
 have i:(cW d.2).val=n-d.2.val:=by rw[eE,aj (by omega)]
 have e:¬cW d.1<=cW d.2:=fun h=>by have:=bb.mp h;omega
 unfold bH bu;rw[aj e];exact⟨i,A⟩
lemma er {n:ℕ} {d:aK n} (h:d.1<=d.2):bH (bH d)=d:=by
 unfold bH bu;by_cases h1:cW d.1<=cW d.2
 . simp only[h1,↓reduceIte,hI,h]
 . simp only[h1,↓reduceIte,hI];by_cases h2:d.2<=d.1
   . rw[ao h2];have e:=cZ h h2;exact al e.symm e
   . simp[h2]
lemma fs {n:ℕ} {d:aK n} (e:IsDiag n d):IsDiag n (bH d):=by
 have h1:=e.1;have h2:=e.2;have B:=d.2.isLt;by_cases h0:d.1.val=0
 . obtain⟨A,i⟩:=ep (d:=d) h0 (by omega);exact⟨by omega,by rintro⟨_,hl⟩;omega⟩
 . obtain⟨A,i⟩:=d7 (d:=d) (by omega) (by omega);exact⟨by omega,by rintro⟨h0',_⟩;omega⟩
lemma hJ {n:ℕ} {d e:aK n} (A:IsDiag n d) (he:IsDiag n e) :Crosses (bH d) (bH e)↔Crosses d e:=by
 have h1:=A.1;have h3:=he.1;have C:=d.2.isLt;have B:=e.2.isLt;by_cases i:d.1.val=0<;>by_cases he0:e.1.val=0
 . obtain⟨a1,a2⟩:=ep (d:=d) i (by omega);obtain⟨b1,b2⟩:=ep (d:=e) he0 (by omega);simp only[Crosses,au,a1,a2,b1,b2];omega
 . obtain⟨a1,a2⟩:=ep (d:=d) i (by omega);obtain⟨b1,b2⟩:=d7 (d:=e) (by omega) (by omega);simp only[Crosses,au,a1,a2,b1,b2];omega
 . obtain⟨a1,a2⟩:=d7 (d:=d) (by omega) (by omega);obtain⟨b1,b2⟩:=ep (d:=e) he0 (by omega);simp only[Crosses,au,a1,a2,b1,b2];omega
 . obtain⟨a1,a2⟩:=d7 (d:=d) (by omega) (by omega);obtain⟨b1,b2⟩:=d7 (d:=e) (by omega) (by omega);simp only[Crosses,au,a1,a2,b1,b2];omega
def bn {n:ℕ} (T:Tri n):Tri n:=⟨T.1.image bH,by
  refine⟨?_,?_,?_⟩
  . intro e he;obtain⟨d,hd,rfl⟩:=an he;exact fs (T.2.1 d hd)
  . intro e₁ h₁ e₂ h₂
    obtain⟨d₁,hd₁,rfl⟩:=an h₁
    obtain⟨d₂,hd₂,rfl⟩:=an h₂
    rw[hJ (T.2.1 d₁ hd₁) (T.2.1 d₂ hd₂)];exact T.2.2.1 d₁ hd₁ d₂ hd₂
  . intro e he hnot
    let e0:=bH e
    have he0:IsDiag n e0:=fs he
    have he0_not:e0∉T.1:=fun h=>
     hnot (aL ⟨e0,h,er (b8 he).le⟩)
    obtain⟨d,hdT,hcr⟩:=T.2.2.2 e0 he0 he0_not
    refine⟨bH d,aL ⟨d,hdT,rfl⟩,?_⟩
    rw[←er (b8 he).le,hJ he0 (T.2.1 d hdT)]
    exact hcr⟩
lemma dK {n:ℕ} (T:Tri n):bn (bn T)=T:=by
 apply cN;ext e;simp only[bn,bc];constructor
 . rintro⟨d',⟨d,i,rfl⟩,rfl⟩;rwa[er (b8 (T.2.1 d i)).le]
 . intro he;exact⟨bH e,⟨e,he,rfl⟩,er (b8 (T.2.1 e he)).le⟩
def gc (n:ℕ):(assoc n) ≃g (assoc n):=
 have hcard:∀T U:Tri n,((bn T).1 \ (bn U).1).card=(T.1 \ U.1).card:=by
  intro T U;have E:∀a b:aK n,IsDiag n a->IsDiag n b->bH a=bH b->a=b:=by
   intro a b ha hb B
   calc a=bH (bH a):=(er (b8 ha).le).symm
     _=bH (bH b):=by rw[B]
     _=b:=er (b8 hb).le
  have i:(bn T).1 \ (bn U).1=(T.1 \ U.1).image bH:=by
   ext e;simp only[bn,mem_sdiff,bc];constructor
   . rintro⟨⟨d,A,rfl⟩,H⟩;exact⟨d,⟨A,fun G=>H ⟨d,G,rfl⟩⟩,rfl⟩
   . rintro⟨d,⟨A,G⟩,rfl⟩;refine⟨⟨d,A,rfl⟩,?_⟩;rintro⟨d',C,heq'⟩;exact G (E d' d (U.2.1 d' C) (T.2.1 d A) heq'▸C)
  rw[i,card_image_of_injOn];intro a ha b hb B;exact E a b (T.2.1 a (cq ha).1) (T.2.1 b (cq hb).1) B
 {toFun:=bn
  invFun:=bn
  left_inv:=dK
  right_inv:=dK
  map_rel_iff':=by
   intro T U
   change (assoc n).Adj (bn T) (bn U)↔(assoc n).Adj T U
   unfold assoc
   simp only[SimpleGraph.fromRel_adj,hcard]
   constructor
   . rintro⟨D,h⟩;exact⟨fun i=>D (af bn i),h⟩
   . rintro⟨D,h⟩
     exact⟨fun i=>D (by have:=af bn i;rwa[dK,dK] at this),h⟩}
lemma ft {n:ℕ} (T U:Tri n) :(assoc n).dist (bn T) (bn U)=(assoc n).dist T U:=by
 let f:=gc n;have e:∀(X Y:Tri n),(assoc n).Reachable X Y->(assoc n).dist (f X) (f Y)<=(assoc n).dist X Y:=by intro X Y h;obtain⟨w,i⟩:=h.exists_walk_length_eq_dist;simpa[i] using (assoc n).dist_le (w.map f.toHom)
 by_cases hr:(assoc n).Reachable T U
 . apply cZ (e T U hr);have h2:=e (f T) (f U) (hr.map f.toHom);simpa[f,gc,dK] using h2
 . have hr':¬(assoc n).Reachable (f T) (f U):=fun h=>
    hr (by simpa[f,gc,dK] using h.map f.toHom)
   change (assoc n).dist (f T) (f U)=(assoc n).dist T U;rw[SimpleGraph.dist_eq_zero_of_not_reachable hr,SimpleGraph.dist_eq_zero_of_not_reachable hr']
lemma gd (m0 m1 m2 m3:ℕ) :O (by unfold o;omega) (bn (am m0 m1 m2 m3))=am m3 m2 m1 m0:=by
 have H:O (by unfold o;omega) (bn (am m0 m1 m2 m3))=O rfl (am m3 m2 m1 m0):=by
  apply g5;intro d;constructor
  . intro N;obtain⟨e,he,L⟩:=an N;have E:=(ar he).2;have h1:(bH e).1.val=d.1.val:=(by simpa using aB L);have h2:(bH e).2.val=d.2.val:=(by simpa using aC L);have K:IsDiag (o m3 m2 m1 m0) (⟨d.1.val,by omega⟩,⟨d.2.val,by omega⟩):=by
     have hr:=fs E.1;refine⟨by dsimp only;have:=hr.1;omega,?_⟩
     rintro⟨h0,hl⟩;dsimp only at h0 hl;apply hr.2;exact⟨by omega,by unfold o at*;omega⟩
    refine bd ⟨bp _,K,?_⟩;have he1:=E.1.1;have he2:e.2.val < m0+m1+m2+m3+4:=e.2.isLt;dsimp only;by_cases he0:e.1.val=0
    . obtain⟨C,B⟩:=ep (d:=e) he0 (by omega);rw[h1] at C;rw[h2] at B;unfold o at B;rcases E.2 with ⟨_,b|b|b⟩|⟨_,_⟩|⟨_,_⟩<;>omega
    . obtain⟨C,B⟩:=d7 (d:=e) (by omega) (by omega);rw[h1] at C;rw[h2] at B;unfold o at C B;rcases E.2 with ⟨a,_⟩|⟨a,b⟩|⟨a,b⟩<;>omega
  . intro N;have G:=(ar N).2;let i:Fin (o m0 m1 m2 m3)×Fin (o m0 m1 m2 m3):=
     (⟨d.1.val,by unfold o;have:=d.1.isLt;unfold o at this;omega⟩,⟨d.2.val,by unfold o;have:=d.2.isLt;unfold o at this;omega⟩)
    have A:IsDiag (o m0 m1 m2 m3) i:=⟨by dsimp only[i];exact G.1.1,fun⟨h0,hl⟩=>G.1.2 ⟨by dsimp only[i] at h0 ⊢;exact h0,by dsimp only[i] at hl ⊢;unfold o at*;omega⟩⟩
    refine aL ⟨bH i,?_,er (b8 A).le⟩;refine bd ⟨bp _,fs A,?_⟩;have h1:d.1.val+2<=d.2.val:=G.1.1;have hlt:d.2.val < m3+m2+m1+m0+4:=d.2.isLt;have D:=G.2;dsimp only at D;by_cases Q:d.1.val=0
    . obtain⟨C,B⟩:=ep (d:=i) Q (by dsimp only[i];omega);rw[C,B];dsimp only[i,o];rcases D with ⟨_,b|b|b⟩|⟨_,_⟩|⟨_,_⟩<;>omega
    . obtain⟨C,B⟩:=d7 (d:=i) (by dsimp only[i];omega) (by dsimp only[i];omega);rw[C,B];dsimp only[i,o];rcases D with ⟨a,_⟩|⟨a,b⟩|⟨a,b⟩<;>omega
 exact H
def dy {n:ℕ} (hn:3<=n) (k:Fin n) (hk:k.val+1 < n) (T:Tri n) :Tri (n+2):=cO (by omega) ⟨k.val,by omega⟩ (by dsimp;omega) (cO hn k hk T)
def dT (n:ℕ) (k:Fin n) (T:Tri (n+2)):Tri n:=aN n k (aN (n+1) ⟨k.val,by omega⟩ T)
lemma fu {n:ℕ} (e:3<=n) (k:Fin n) (hk:k.val+1 < n) (T:Tri n):dT n k (dy e k hk T)=T:=by unfold dT dy;rw[fm,fm]
lemma fv {n:ℕ} (e:3<=n) (k:Fin n) (hk:k.val+1 < n) (T:Tri n) :(⟨k.val,by omega⟩,⟨k.val+2,by omega⟩)∈(dy e k hk T).1:=cl _ _
lemma fw {n:ℕ} (e:3<=n) (k:Fin n) (T U:Tri (n+2)) :(assoc n).dist (dT n k T) (dT n k U)<=(assoc (n+2)).dist T U:=by
 have h1:=(fV (by omega) (aO (n+1) ⟨k.val,by omega⟩) (dv _ _) (dS _ _) (ci (by omega) T U)).2
 have h2:=(fV e (aO n k) (dv _ _) (dS _ _) (ci (by omega) (aN (n+1) ⟨k.val,by omega⟩ T) (aN (n+1) ⟨k.val,by omega⟩ U))).2
 exact le_trans h2 h1
def dj (m0 m1 m2 m3:ℕ) (hm3:1<=m3) (U:Tri (o m0 m1 m2 m3)) :Tri (o (m0+2) (m1+2) (m2+2) (m3+2)):=
 let U1:Tri (o m0 m1 m2 m3+2):=
  dy (by unfold o;omega) ⟨m0+m1+m2+3,by unfold o;omega⟩ (by dsimp;unfold o;omega) U
 let U2:Tri (o m0 m1 m2 m3+4):=
  dy (by unfold o;omega) ⟨m0+m1+2,by unfold o;omega⟩ (by dsimp;unfold o;omega) U1
 let U3:Tri (o m0 m1 m2 m3+6):=
  dy (by unfold o;omega) ⟨m0+1,by unfold o;omega⟩ (by dsimp;unfold o;omega) U2
 let U4:Tri (o m0 m1 m2 m3+8):=
  dy (by unfold o;omega) ⟨1,by unfold o;omega⟩ (by change 1+1 < o m0 m1 m2 m3+6;unfold o;omega) (az 1 U3)
 O (by unfold o;omega) (az (o m0 m1 m2 m3+6) U4)
def el (m0 m1 m2 m3:ℕ) (V:Tri (o (m0+2) (m1+2) (m2+2) (m3+2))) :Tri (o m0 m1 m2 m3):=
 let V4:Tri (o m0 m1 m2 m3+8):=az 2 (O (by unfold o;omega) V)
 let V3:Tri (o m0 m1 m2 m3+6):=
  az (o m0 m1 m2 m3+5) (dT (o m0 m1 m2 m3+6) ⟨1,by unfold o;omega⟩ V4)
 let V2:Tri (o m0 m1 m2 m3+4):=
  dT (o m0 m1 m2 m3+4) ⟨m0+1,by unfold o;omega⟩ V3
 let V1:Tri (o m0 m1 m2 m3+2):=
  dT (o m0 m1 m2 m3+2) ⟨m0+m1+2,by unfold o;omega⟩ V2
 dT (o m0 m1 m2 m3) ⟨m0+m1+m2+3,by unfold o;omega⟩ V1
lemma hK (m0 m1 m2 m3:ℕ) (hm3:1<=m3) (U:Tri (o m0 m1 m2 m3)) :el m0 m1 m2 m3 (dj m0 m1 m2 m3 hm3 U)=U:=by
 unfold el dj;have i:∀{a b:ℕ} (h1:a=b) (h2:b=a) (T:Tri a),O h2 (O h1 T)=T:=by intro a b h1 _ _;subst h1;rfl
 have e:∀{n a b:ℕ} (h:a+b=n) (T:Tri n),az b (az a T)=T:=by intro n a b h T;rw[fY,h,←f0,Nat.mod_self,fZ]
 simp only[i];rw[e (by omega),fu,e (by omega),fu,fu,fu]
lemma jS (m0 m1 m2 m3:ℕ) (hm3:1<=m3) :Function.Injective (dj m0 m1 m2 m3 hm3):=Function.LeftInverse.injective (hK m0 m1 m2 m3 hm3)
lemma jT (m0 m1 m2 m3:ℕ) (R V:Tri (o (m0+2) (m1+2) (m2+2) (m3+2))) :(assoc (o m0 m1 m2 m3)).dist (el m0 m1 m2 m3 R) (el m0 m1 m2 m3 V)<=(assoc (o (m0+2) (m1+2) (m2+2) (m3+2))).dist R V:=by
 unfold el;have h1:=fw (n:=o m0 m1 m2 m3) (by unfold o;omega) ⟨m0+m1+m2+3,by unfold o;omega⟩
 have h2:=fw (n:=o m0 m1 m2 m3+2) (by unfold o;omega) ⟨m0+m1+2,by unfold o;omega⟩
 have h3:=fw (n:=o m0 m1 m2 m3+4) (by unfold o;omega) ⟨m0+1,by unfold o;omega⟩
 have B:=fw (n:=o m0 m1 m2 m3+6) (by unfold o;omega) ⟨1,by unfold o;omega⟩
 have i:∀X Y:Tri (o m0 m1 m2 m3+6),(assoc (o m0 m1 m2 m3+6)).dist (az (o m0 m1 m2 m3+5) X) (az (o m0 m1 m2 m3+5) Y)=(assoc (o m0 m1 m2 m3+6)).dist X Y:=fun X Y=>by
  simpa[dZ,show o m0 m1 m2 m3+6≠0 by unfold o;omega] using f4 (n:=o m0 m1 m2 m3+6) (k:=o m0 m1 m2 m3+5) X Y
 have A:∀X Y:Tri (o m0 m1 m2 m3+8),(assoc (o m0 m1 m2 m3+8)).dist (az 2 X) (az 2 Y)=(assoc (o m0 m1 m2 m3+8)).dist X Y:=fun X Y=>by
  simpa[dZ,show o m0 m1 m2 m3+8≠0 by unfold o;omega] using f4 (n:=o m0 m1 m2 m3+8) (k:=2) X Y
 have e:∀{a b:ℕ} (h:a=b) (X Y:Tri a),(assoc b).dist (O h X) (O h Y)=(assoc a).dist X Y:=by intro a b h _ _;subst h;rfl
 calc (assoc (o m0 m1 m2 m3)).dist _ _
   <=_:=h1 _ _
   _<=_:=h2 _ _
   _<=_:=h3 _ _
   _=_:=i _ _
   _<=_:=B _ _
   _=_:=A _ _
   _=_:=e (by unfold o;omega) R V
def dz (k x:ℕ):ℕ:=if x<=k then x else if x<=k+2 then k else x-2
lemma cj {k x:ℕ} (h:x<=k):dz k x=x:=by unfold dz;rw[ao h]
lemma fx {k x:ℕ} (h1:k < x) (h2:x<=k+2):dz k x=k:=by unfold dz;rw[aj (by omega),ao h2]
lemma cE {k x:ℕ} (h:k+2 < x):dz k x=x-2:=by unfold dz;rw[aj (by omega),aj (by omega)]
def c7 (m0 m1 m2 m3 u:ℕ):ℕ:=if u<=1 then 0 else if u<=m0+1 then u-1 else if u<=m0+4 then m0+1 else if u<=m0+m1+4 then u-3 else if u<=m0+m1+7 then m0+m1+2 else if u<=m0+m1+m2+7 then u-5 else if u<=m0+m1+m2+10 then m0+m1+m2+3 else if u<=m0+m1+m2+m3+10 then u-7 else 0
lemma hO (m0 m1 m2 m3:ℕ) (hm3:1<=m3) (u:Fin (o m0 m1 m2 m3+8)) :
 let v:=(ak 2 u).val
 let w:=dz 1 v
 let r:=if w=0 then o m0 m1 m2 m3+5 else w-1
 let H:=dz (m0+1) r
 let K:=dz (m0+m1+2) H
 dz (m0+m1+m2+3) K=c7 m0 m1 m2 m3 u.val:=by
 have hu:u.val < m0+m1+m2+m3+12:=by have:=u.isLt;unfold o at this;omega
 have e:u.val+2 < m0+m1+m2+m3+12->(ak 2 u).val=u.val+2:=fun h=>by
  dsimp[ak];unfold o;exact aW h
 have i:m0+m1+m2+m3+12<=u.val+2->(ak 2 u).val=u.val+2-(m0+m1+m2+m3+12):=fun h=>by
  dsimp[ak];unfold o;rw[Nat.mod_eq_sub_mod h,aW (by omega)]
 dsimp only;unfold c7;by_cases h1:u.val<=1
 . rw[ao h1,e (by omega),fx (k:=1) (by omega) (by omega),aj (by omega),
    cj (k:=m0+1) (by omega),cj (k:=m0+m1+2) (by omega),
    cj (k:=m0+m1+m2+3) (by omega)]
 . by_cases h2:u.val<=m0+1
   . rw[aj h1,ao h2,e (by omega),cE (k:=1) (by omega),aj (by omega),
      cj (k:=m0+1) (by omega),cj (k:=m0+m1+2) (by omega),
      cj (k:=m0+m1+m2+3) (by omega)];omega
   . by_cases h3:u.val<=m0+4
     . rw[aj h1,aj h2,ao h3,e (by omega),cE (k:=1) (by omega),aj (by omega)];by_cases L:u.val=m0+2
       . rw[cj (k:=m0+1) (by omega),cj (k:=m0+m1+2) (by omega),
          cj (k:=m0+m1+m2+3) (by omega)];omega
       . rw[fx (k:=m0+1) (by omega) (by omega),cj (k:=m0+m1+2) (by omega),
          cj (k:=m0+m1+m2+3) (by omega)]
     . by_cases A:u.val<=m0+m1+4
       . rw[aj h1,aj h2,aj h3,ao A,e (by omega),cE (k:=1) (by omega),
          aj (by omega),cE (k:=m0+1) (by omega),
          cj (k:=m0+m1+2) (by omega),cj (k:=m0+m1+m2+3) (by omega)];omega
       . by_cases B:u.val<=m0+m1+7
         . rw[aj h1,aj h2,aj h3,aj A,ao B,e (by omega),
            cE (k:=1) (by omega),aj (by omega),cE (k:=m0+1) (by omega)]
           by_cases T:u.val=m0+m1+5
           . rw[cj (k:=m0+m1+2) (by omega),cj (k:=m0+m1+m2+3) (by omega)];omega
           . rw[fx (k:=m0+m1+2) (by omega) (by omega),cj (k:=m0+m1+m2+3) (by omega)]
         . by_cases C:u.val<=m0+m1+m2+7
           . rw[aj h1,aj h2,aj h3,aj A,aj B,ao C,
              e (by omega),cE (k:=1) (by omega),aj (by omega),
              cE (k:=m0+1) (by omega),cE (k:=m0+m1+2) (by omega),
              cj (k:=m0+m1+m2+3) (by omega)];omega
           . by_cases D:u.val<=m0+m1+m2+10
             . rw[aj h1,aj h2,aj h3,aj A,aj B,aj C,ao D,
                e (by omega),cE (k:=1) (by omega),aj (by omega),
                cE (k:=m0+1) (by omega),cE (k:=m0+m1+2) (by omega)]
               by_cases Q:u.val=m0+m1+m2+8
               . rw[cj (k:=m0+m1+m2+3) (by omega)];omega
               . rw[fx (k:=m0+m1+m2+3) (by omega) (by omega)]
             . by_cases E:u.val<=m0+m1+m2+m3+10
               . rw[aj h1,aj h2,aj h3,aj A,aj B,aj C,aj D,ao E];by_cases N:u.val=m0+m1+m2+m3+10
                 . rw[i (by omega),show u.val+2-(m0+m1+m2+m3+12)=0 by omega,
                    cj (k:=1) (by omega),ao rfl,
                    cE (k:=m0+1) (by unfold o;omega),
                    cE (k:=m0+m1+2) (by unfold o;omega),
                    cE (k:=m0+m1+m2+3) (by unfold o;omega)]
                   unfold o;omega
                 . rw[e (by omega),cE (k:=1) (by omega),aj (by omega),
                    cE (k:=m0+1) (by omega),cE (k:=m0+m1+2) (by omega),
                    cE (k:=m0+m1+m2+3) (by omega)];omega
               . have G:u.val=m0+m1+m2+m3+11:=by omega
                 rw[aj h1,aj h2,aj h3,aj A,aj B,aj C,aj D,aj E,i (by omega),show u.val+2-(m0+m1+m2+m3+12)=1 by omega,cj (k:=1) aw,aj (by omega),cj (k:=m0+1) (by omega),cj (k:=m0+m1+2) (by omega),cj (k:=m0+m1+m2+3) (by omega)]
lemma jU (m0 m1 m2 m3:ℕ) (hm3:1<=m3) :el m0 m1 m2 m3 (am (m0+2) (m1+2) (m2+2) (m3+2))=am m0 m1 m2 m3:=by
 apply aV;intro d hd;have A:∀{n:ℕ} (k:Fin n) (T:Tri (n+2)) (e:aK n),e∈(dT n k T).1->∃x∈T.1,e.1.val=dz k.val x.1.val/\e.2.val=dz k.val x.2.val:=by intro n k T e he;simp only[dT,aN,push,bO,bD,bc] at he;obtain⟨⟨e1,⟨⟨x,e0,rfl⟩,_⟩,rfl⟩,_⟩:=he;refine⟨x,e0,?_,?_⟩<;>(simp only[J,aR,dz];split_ifs<;>omega)
 have E:IsDiag (o m0 m1 m2 m3) d:=(el m0 m1 m2 m3 _).2.1 d hd;unfold el at hd;obtain⟨d1,hd1,Y,a4⟩:=A ⟨m0+m1+m2+3,by unfold o;omega⟩ _ d hd
 obtain⟨d2,c1,V,b3⟩:=A ⟨m0+m1+2,by unfold o;omega⟩ _ d1 hd1
 obtain⟨d3,c2,a6,b4⟩:=A ⟨m0+1,by unfold o;omega⟩ _ d2 c1
 obtain⟨U,d0,Q⟩:=an c2;obtain⟨d5,c3,Z,a7⟩:=A ⟨1,by unfold o;omega⟩ _ U d0
 obtain⟨B,cs,N⟩:=an c3;have D:eD (m0+2) (m1+2) (m2+2) (m3+2) (⟨B.1.val,by unfold o;have:=B.1.isLt;unfold o at this;omega⟩,⟨B.2.val,by unfold o;have:=B.2.isLt;unfold o at this;omega⟩):=by
  have hc:∀{a b:ℕ} (h:a=b) (X:Tri a) (x:aK b),x∈(O h X).1->(⟨x.1.val,by omega⟩,⟨x.2.val,by omega⟩)∈X.1:=by intro a b h X x hx;subst h;exact hx
  exact (ar (hc (by unfold o;omega) _ B cs)).2
 have i:∀x:Fin (o m0 m1 m2 m3+6),(ak (o m0 m1 m2 m3+5) x).val=if x.val=0 then o m0 m1 m2 m3+5 else x.val-1:=by
  intro x;dsimp[ak];have:=x.isLt;split_ifs with h
  . rw[h,Nat.zero_add,aW (by omega)]
  . rw[show x.val+(o m0 m1 m2 m3+5)=(x.val-1)+(o m0 m1 m2 m3+6) by omega,
     Nat.add_mod_right,aW (by omega)]
 have c0:(d.1.val=c7 m0 m1 m2 m3 B.1.val/\d.2.val=c7 m0 m1 m2 m3 B.2.val)\/(d.1.val=c7 m0 m1 m2 m3 B.2.val/\d.2.val=c7 m0 m1 m2 m3 B.1.val):=by
  have L:=aB N;have G:=aC N;have H:=aB Q;have K:=aC Q;have he1:=hO m0 m1 m2 m3 hm3 B.1;have he2:=hO m0 m1 m2 m3 hm3 B.2;have bs:(d5.1.val=(ak 2 B.1).val/\d5.2.val=(ak 2 B.2).val)\/(d5.1.val=(ak 2 B.2).val/\d5.2.val=(ak 2 B.1).val):=by
   unfold aA bu at L G;split_ifs at L G
   . exact ab ⟨L.symm,G.symm⟩
   . exact ac ⟨L.symm,G.symm⟩
  have b7:(d3.1.val=(if U.1.val=0 then o m0 m1 m2 m3+5 else U.1.val-1)/\d3.2.val=(if U.2.val=0 then o m0 m1 m2 m3+5 else U.2.val-1))\/(d3.1.val=(if U.2.val=0 then o m0 m1 m2 m3+5 else U.2.val-1)/\d3.2.val=(if U.1.val=0 then o m0 m1 m2 m3+5 else U.1.val-1)):=by
   unfold aA bu at H K;split_ifs at H K
   . exact ab ⟨by rw[←H,i],by rw[←K,i]⟩
   . exact ac ⟨by rw[←H,i],by rw[←K,i]⟩
  rcases bs with ⟨b0,b5⟩|⟨b0,b5⟩<;>rcases b7 with ⟨a5,b6⟩|⟨a5,b6⟩
  . left;exact⟨by rw[Y,V,a6,a5,Z,b0];exact he1,
     by rw[a4,b3,b4,b6,a7,b5];exact he2⟩
  . right;exact⟨by rw[Y,V,a6,a5,a7,b5];exact he2,
     by rw[a4,b3,b4,b6,Z,b0];exact he1⟩
  . right;exact⟨by rw[Y,V,a6,a5,Z,b0];exact he2,
     by rw[a4,b3,b4,b6,a7,b5];exact he1⟩
  . left;exact⟨by rw[Y,V,a6,a5,a7,b5];exact he1,
     by rw[a4,b3,b4,b6,Z,b0];exact he2⟩
 have bz:∀u:ℕ,u < m0+m1+m2+m3+12->(u=0->c7 m0 m1 m2 m3 u=0)/\(u<=m0+3->c7 m0 m1 m2 m3 u<=m0+1)/\(u=m0+m1+6->c7 m0 m1 m2 m3 u=m0+m1+2)/\(m0+3<=u/\u<=m0+m1+6->m0+1<=c7 m0 m1 m2 m3 u/\c7 m0 m1 m2 m3 u<=m0+m1+2)/\(m0+m1+6<=u/\u<=m0+m1+m2+9->m0+m1+2<=c7 m0 m1 m2 m3 u/\c7 m0 m1 m2 m3 u<=m0+m1+m2+3)/\(m0+m1+m2+9<=u->c7 m0 m1 m2 m3 u=0\/m0+m1+m2+3<=c7 m0 m1 m2 m3 u):=by
  intro u hu;unfold c7;by_cases h1:u<=1
  . rw[ao h1];refine⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  . rw[aj h1];by_cases h2:u<=m0+1
    . rw[ao h2];refine⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
    . rw[aj h2];by_cases h3:u<=m0+4
      . rw[ao h3];refine⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
      . rw[aj h3];by_cases h4:u<=m0+m1+4
        . rw[ao h4];refine⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
        . rw[aj h4];by_cases h5:u<=m0+m1+7
          . rw[ao h5];refine⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
          . rw[aj h5];by_cases h6:u<=m0+m1+m2+7
            . rw[ao h6];refine⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
            . rw[aj h6];by_cases h7:u<=m0+m1+m2+10
              . rw[ao h7];refine⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
              . rw[aj h7];by_cases h8:u<=m0+m1+m2+m3+10
                . rw[ao h8];refine⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
                . rw[aj h8];refine⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
 have e4:=bz B.1.val (by have:=B.1.isLt;unfold o at this;omega);have e5:=bz B.2.val (by have:=B.2.isLt;unfold o at this;omega);have e2:B.1.val+2<=B.2.val:=D.1.1;have e3:d.1.val+2<=d.2.val:=E.1;have C:=D.2;dsimp only at C;refine bd ⟨bp _,E,?_⟩;clear A hd d1 hd1 Y a4 d2 c1 V b3 d3 c2 a6 b4 U d0 Q d5 c3 Z a7 cs N D i bz E;rcases C with ⟨a,b|b|b⟩|⟨a,b⟩|⟨a,b⟩<;>
 rcases c0 with ⟨p1,p2⟩|⟨p1,p2⟩<;>omega
lemma jV (m0 m1 m2 m3:ℕ) (hm3:1<=m3) (U:Tri (o m0 m1 m2 m3)) :(assoc (o m0 m1 m2 m3)).dist (am m0 m1 m2 m3) U<=(assoc (o (m0+2) (m1+2) (m2+2) (m3+2))).dist (am (m0+2) (m1+2) (m2+2) (m3+2)) (dj m0 m1 m2 m3 hm3 U):=by have h:=jT m0 m1 m2 m3 (am (m0+2) (m1+2) (m2+2) (m3+2)) (dj m0 m1 m2 m3 hm3 U);rwa[jU m0 m1 m2 m3 hm3,hK] at h
lemma jW (m0 m1 m2 m3:ℕ) (hm3:1<=m3) (U:Tri (o m0 m1 m2 m3)) :(⟨1,by unfold o;omega⟩,⟨o (m0+2) (m1+2) (m2+2) (m3+2)-1,by unfold o;omega⟩)∈ (dj m0 m1 m2 m3 hm3 U).1/\(⟨m0+2,by unfold o;omega⟩,⟨m0+4,by unfold o;omega⟩)∈ (dj m0 m1 m2 m3 hm3 U).1/\(⟨m0+m1+5,by unfold o;omega⟩,⟨m0+m1+7,by unfold o;omega⟩)∈ (dj m0 m1 m2 m3 hm3 U).1/\(⟨m0+m1+m2+8,by unfold o;omega⟩,⟨m0+m1+m2+10,by unfold o;omega⟩)∈ (dj m0 m1 m2 m3 hm3 U).1:=by
 have B:∀{n:ℕ} (hn:3<=n) (k:Fin n) (hk:k.val+1 < n) (T:Tri n) {d:aK n},d∈T.1->(⟨if d.1.val<=k.val then d.1.val else d.1.val+2,by have:=d.1.isLt;split_ifs<;>omega⟩,⟨if d.2.val<=k.val then d.2.val else d.2.val+2,by have:=d.2.isLt;split_ifs<;>omega⟩)∈ (dy hn k hk T).1:=by
  intro n hn k hk T d hd;have h1:J (cn n k) d∈(cO hn k hk T).1:=ca (aL ⟨d,hd,rfl⟩);have h2:J (cn (n+1) ⟨k.val,by omega⟩) (J (cn n k) d)∈ (dy hn k hk T).1:=ca (aL ⟨_,h1,rfl⟩)
  convert h2 using 1
  ext<;>simp only[J,dD]<;>split_ifs<;>omega
 let U1:Tri (o m0 m1 m2 m3+2):=
  dy (by unfold o;omega) ⟨m0+m1+m2+3,by unfold o;omega⟩ (by dsimp;unfold o;omega) U
 let V:Tri (o m0 m1 m2 m3+4):=
  dy (by unfold o;omega) ⟨m0+m1+2,by unfold o;omega⟩ (by dsimp;unfold o;omega) U1
 let G:Tri (o m0 m1 m2 m3+6):=
  dy (by unfold o;omega) ⟨m0+1,by unfold o;omega⟩ (by dsimp;unfold o;omega) V
 let H:Tri (o m0 m1 m2 m3+8):=
  dy (by unfold o;omega) ⟨1,by unfold o;omega⟩ (by change 1+1 < o m0 m1 m2 m3+6;unfold o;omega) (az 1 G)
 have i:∀(a b:ℕ) (ha:a < o m0 m1 m2 m3+8) (hb:b < o m0 m1 m2 m3+8),(⟨a,ha⟩,⟨b,hb⟩)∈(az (o m0 m1 m2 m3+6) H).1->(⟨a,by unfold o at ha ⊢;omega⟩,⟨b,by unfold o at hb ⊢;omega⟩)∈ (dj m0 m1 m2 m3 hm3 U).1:=by
  intro a b ha hb e;have hc:∀{E L:ℕ} (h:E=L) (X:Tri E) (x:Fin E×Fin E),x∈X.1->(⟨x.1.val,by omega⟩,⟨x.2.val,by omega⟩)∈(O h X).1:=by intro E L h X x hx;subst h;exact hx
  exact hc (by unfold o;omega) (az (o m0 m1 m2 m3+6) H) (⟨a,ha⟩,⟨b,hb⟩) e
 have A:∀(x y:Fin (o m0 m1 m2 m3+8)),(x,y)∈H.1->aA (o m0 m1 m2 m3+6) (x,y)∈(az (o m0 m1 m2 m3+6) H).1:=fun x y h=>
  aL ⟨(x,y),h,rfl⟩
 have D:∀(a b:ℕ) (K:a<=b) (hb:b+1 < o m0 m1 m2 m3+6),(⟨a,by omega⟩,⟨b,by omega⟩)∈G.1->(⟨a+1,by omega⟩,⟨b+1,by omega⟩)∈(az 1 G).1:=by
  intro a b K hb e;have hi:aA 1 (⟨a,by omega⟩,⟨b,by omega⟩)∈(az 1 G).1:=aL ⟨_,e,rfl⟩
  convert hi using 1
  unfold aA bu ak;have N:(a+1)%(o m0 m1 m2 m3+6)=a+1:=aW (by omega);have Q:(b+1)%(o m0 m1 m2 m3+6)=b+1:=aW (by omega);simp only[bb,N,Q,ao (by omega:a+1<=b+1)]
 have C:∀(a b:ℕ) (ha:2<=a) (K:a<=b) (hb:b < o m0 m1 m2 m3+8),aA (o m0 m1 m2 m3+6) (⟨a,by omega⟩,⟨b,hb⟩)=(⟨a-2,by omega⟩,⟨b-2,by omega⟩):=by
  intro a b ha K hb;unfold aA bu ak;have N:(a+(o m0 m1 m2 m3+6))%(o m0 m1 m2 m3+8)=a-2:=by rw[show a+(o m0 m1 m2 m3+6)=(a-2)+(o m0 m1 m2 m3+8) by omega,Nat.add_mod_right,aW (by omega)]
  have Q:(b+(o m0 m1 m2 m3+6))%(o m0 m1 m2 m3+8)=b-2:=by rw[show b+(o m0 m1 m2 m3+6)=(b-2)+(o m0 m1 m2 m3+8) by omega,Nat.add_mod_right,aW (by omega)]
  simp only[bb,N,Q,ao (by omega:a-2<=b-2)]
 have he0:(⟨1,by unfold o;omega⟩,⟨3,by unfold o;omega⟩)∈H.1:=fv _ _ _ _
 have b5:(⟨m0+1,by unfold o;omega⟩,⟨m0+3,by unfold o;omega⟩)∈G.1:=fv _ _ _ _
 have b7:=D (m0+1) (m0+3) (by omega) (by unfold o;omega) b5;have a4:(⟨m0+4,by unfold o;omega⟩,⟨m0+6,by unfold o;omega⟩)∈H.1:=by
  have e:=B (by unfold o;omega) ⟨1,by unfold o;omega⟩ (by change 1+1 < o m0 m1 m2 m3+6;unfold o;omega) (az 1 G) b7
  convert e using 1;exact al (ad (by dsimp only;rw[aj (by omega)])) (ad (by dsimp only;rw[aj (by omega)]))
 have b6:(⟨m0+m1+2,by unfold o;omega⟩,⟨m0+m1+4,by unfold o;omega⟩)∈V.1:=fv _ _ _ _
 have a6:(⟨m0+m1+4,by unfold o;omega⟩,⟨m0+m1+6,by unfold o;omega⟩)∈G.1:=by
  have e:=B (by unfold o;omega) ⟨m0+1,by unfold o;omega⟩ (by change (m0+1)+1 < o m0 m1 m2 m3+4;unfold o;omega) V b6
  convert e using 1;exact al (ad (by dsimp only;rw[aj (by omega)])) (ad (by dsimp only;rw[aj (by omega)]))
 have Z:=D (m0+m1+4) (m0+m1+6) (by omega) (by unfold o;omega) a6;have a5:(⟨m0+m1+7,by unfold o;omega⟩,⟨m0+m1+9,by unfold o;omega⟩)∈H.1:=by
  have e:=B (by unfold o;omega) ⟨1,by unfold o;omega⟩ (by change 1+1 < o m0 m1 m2 m3+6;unfold o;omega) (az 1 G) Z
  convert e using 1;exact al (ad (by dsimp only;rw[aj (by omega)])) (ad (by dsimp only;rw[aj (by omega)]))
 have a7:(⟨m0+m1+m2+3,by unfold o;omega⟩,⟨m0+m1+m2+5,by unfold o;omega⟩)∈U1.1:=fv _ _ _ _
 have b4:(⟨m0+m1+m2+5,by unfold o;omega⟩,⟨m0+m1+m2+7,by unfold o;omega⟩)∈V.1:=by
  have e:=B (by unfold o;omega) ⟨m0+m1+2,by unfold o;omega⟩ (by change (m0+m1+2)+1 < o m0 m1 m2 m3+2;unfold o;omega) U1 a7
  convert e using 1;exact al (ad (by dsimp only;rw[aj (by omega)])) (ad (by dsimp only;rw[aj (by omega)]))
 have Y:(⟨m0+m1+m2+7,by unfold o;omega⟩,⟨m0+m1+m2+9,by unfold o;omega⟩)∈G.1:=by
  have e:=B (by unfold o;omega) ⟨m0+1,by unfold o;omega⟩ (by change (m0+1)+1 < o m0 m1 m2 m3+4;unfold o;omega) V b4
  convert e using 1;exact al (ad (by dsimp only;rw[aj (by omega)])) (ad (by dsimp only;rw[aj (by omega)]))
 have b0:=D (m0+m1+m2+7) (m0+m1+m2+9) (by omega) (by unfold o;omega) Y;have b3:(⟨m0+m1+m2+10,by unfold o;omega⟩,⟨m0+m1+m2+12,by unfold o;omega⟩)∈H.1:=by
  have e:=B (by unfold o;omega) ⟨1,by unfold o;omega⟩ (by change 1+1 < o m0 m1 m2 m3+6;unfold o;omega) (az 1 G) b0
  convert e using 1;exact al (ad (by dsimp only;rw[aj (by omega)])) (ad (by dsimp only;rw[aj (by omega)]))
 refine⟨?_,?_,?_,?_⟩
 . have e:=i 1 (o m0 m1 m2 m3+7) (by unfold o;omega) (by unfold o;omega) (by
       have hr:=A _ _ he0;convert hr using 1;unfold aA bu ak;have N:(1+(o m0 m1 m2 m3+6))%(o m0 m1 m2 m3+8)=o m0 m1 m2 m3+7:=(by rw[aW (by omega)];omega);have Q:(3+(o m0 m1 m2 m3+6))%(o m0 m1 m2 m3+8)=1:=(by rw[show 3+(o m0 m1 m2 m3+6)=1+(o m0 m1 m2 m3+8) by omega,Nat.add_mod_right,aW (by unfold o;omega)]);simp only[bb,N,Q,aj (by unfold o;omega:¬o m0 m1 m2 m3+7<=1)])
   convert e using 1;exact al rfl (ad (by dsimp only;unfold o;omega))
 . exact i (m0+2) (m0+4) (by unfold o;omega) (by unfold o;omega)
    (by have e:=A _ _ a4
        rwa[C (m0+4) (m0+6) (by omega) (by omega) (by unfold o;omega)] at e)
 . exact i (m0+m1+5) (m0+m1+7) (by unfold o;omega) (by unfold o;omega)
    (by have e:=A _ _ a5
        rwa[C (m0+m1+7) (m0+m1+9) (by omega) (by omega) (by unfold o;omega)] at e)
 . exact i (m0+m1+m2+8) (m0+m1+m2+10) (by unfold o;omega) (by unfold o;omega)
    (by have e:=A _ _ b3
        rwa[C (m0+m1+m2+10) (m0+m1+m2+12) (by omega) (by omega) (by unfold o;omega)] at e)
lemma jX {n:ℕ} (hn:3<=n) (S:bf (aK n)) (U:∀d∈S,IsDiag n d) (a4:∀D∈S,∀G∈S,¬Crosses D G) (a7:S.card=n-3):IsTriangulation n S:=by
 have Z:∀k:ℕ,∀A:bf (aK n),(univ.filter (IsDiag n)).card-A.card=k->(∀d∈A,IsDiag n d)->(∀D∈A,∀G∈A,¬Crosses D G)->∃T:Tri n,A⊆T.1:=by
  intro k;induction k with
  | zero=>
   intro A hk i B;have H:A⊆univ.filter (IsDiag n):=fun d hd=>
    bd ⟨bp _,i d hd⟩
   have C:A=univ.filter (IsDiag n):=eq_of_subset_of_card_le H (by omega);refine⟨⟨A,i,B,?_⟩,Subset.refl _⟩;intro d hd Y;exact be (C▸bd ⟨bp _,hd⟩) Y
  | succ k ih=>
   intro A hk i B;by_cases E:∀d,IsDiag n d->d∉A->∃e∈A,Crosses d e
   . exact⟨⟨A,i,B,E⟩,Subset.refl _⟩
   . push Not at E;obtain⟨d,X,K,L⟩:=E;have H:A⊆univ.filter (IsDiag n):=fun e he=>
      bd ⟨bp _,i e he⟩
     have hlt:A.card < (univ.filter (IsDiag n)).card:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨H,fun C=>
       K (C▸bd ⟨bp _,X⟩)⟩)
     have V:(insert d A).card=A.card+1:=card_insert_of_notMem K;obtain⟨T,hT⟩:=ih (insert d A) (by omega) (fun e he=>by rcases aQ.mp he with rfl|h;exact X;exact i e h) (fun N h₁ Q h₂=>by
       rcases aQ.mp h₁ with rfl|a₁<;>
       rcases aQ.mp h₂ with rfl|a₂
       . exact eS _
       . exact L Q a₂
       . exact fun h=>L N a₁ (eB h)
       . exact B N a₁ Q a₂)
     exact⟨T,(subset_insert d A).trans hT⟩
 obtain⟨T,a6⟩:=Z _ S rfl U a4;have a5:T.1.card=n-3:=cV hn T;have C:S=T.1:=eq_of_subset_of_card_le a6 (by omega);exact C▸T.2
def dd {n:ℕ} (hn:3<=n) (S:bf (aK n)) (hdiag:∀d∈S,IsDiag n d) (hnc:∀d₁∈S,∀d₂∈S,¬Crosses d₁ d₂) (hcard:S.card=n-3):Tri n:=⟨S,jX hn S hdiag hnc hcard⟩
lemma ba {a b c:ℕ} (h1:a=b) (h2:b=c) (T:Tri a) :O h2 (O h1 T)=O (h1.trans h2) T:=by subst h1;subst h2;rfl
lemma ce {a:ℕ} (T:Tri a):O rfl T=T:=rfl
lemma aq {u v:ℕ} (h:u=v) (X:Tri u) (x:aK v) :x∈(O h X).1↔(⟨x.1.val,by omega⟩,⟨x.2.val,by omega⟩)∈X.1:=by subst h;rfl
lemma bk {a b:ℕ} (h:a=b) (X Y:Tri a) :(assoc b).dist (O h X) (O h Y)=(assoc a).dist X Y:=by subst h;rfl
lemma gf {n a j:ℕ} (e:1<=a) (i:a+1 < n) (A:1<=j) :IsDiag (n+j) (⟨a,by omega⟩,⟨a+j+1,by omega⟩):=⟨by dsimp;omega,by rintro⟨h0,_⟩;dsimp only at h0;omega⟩
def bC {n:ℕ} (a:ℕ) (ha1:1<=a) (ha2:a+1 < n) (j:ℕ) (P:Tri (j+2)) (T:Tri n):Tri (n+j):=if hj:j=0 then O (by omega) T else a9 (a:=⟨a,by omega⟩) (b:=⟨a+j+1,by omega⟩) (gf ha1 ha2 (by omega)) (O (by dsimp;omega) P) (O (by dsimp;omega) T)
lemma eX {n:ℕ} (a:ℕ) (e:1<=a) (i:a+1 < n) (j:ℕ) (A:1<=j) (P:Tri (j+2)) (T:Tri n) :O (by dsimp;omega) (aG (⟨a,by omega⟩:Fin (n+j)) ⟨a+j+1,by omega⟩ (by dsimp;omega)
   (bC a e i j P T))=T:=by
 unfold bC;rw[dif_neg (by omega:j≠0),ej,ba,ce]
lemma hZ {n:ℕ} (a:ℕ) (e:1<=a) (i:a+1 < n) (j:ℕ) (A:1<=j) (P:Tri (j+2)) (T:Tri n) :O (by dsimp;omega) (bh (⟨a,by omega⟩:Fin (n+j)) ⟨a+j+1,by omega⟩ (by dsimp;omega)
   (bC a e i j P T))=P:=by
 unfold bC;rw[dif_neg (by omega:j≠0),fo,ba,ce]
lemma gg {n:ℕ} (a:ℕ) (e:1<=a) (i:a+1 < n) (j:ℕ) (A:1<=j) (P:Tri (j+2)) (T:Tri n) :(⟨a,by omega⟩,⟨a+j+1,by omega⟩)∈(bC a e i j P T).1:=by unfold bC;rw[dif_neg (by omega:j≠0)];exact cl _ _
lemma h9 {n:ℕ} (a:ℕ) (A:1<=a) (B:a+1 < n) (j:ℕ) (P:Tri (j+2)) (T:Tri n) {d:aK n} (D:d∈T.1) :(⟨if d.1.val<=a then d.1.val else d.1.val+j,by have:=d.1.isLt;split_ifs<;>omega⟩,⟨if d.2.val<=a then d.2.val else d.2.val+j,by have:=d.2.isLt;split_ifs<;>omega⟩)∈ (bC a A B j P T).1:=by
 unfold bC;by_cases C:j=0
 . subst C;rw[dif_pos rfl,aq];convert D using 1;exact al (ad (by simp)) (ad (by simp))
 . rw[dif_neg C];let e:Fin (n+j):=⟨a,by omega⟩
   let i:Fin (n+j):=⟨a+j+1,by omega⟩
   have hd':(⟨d.1.val,by have:=d.1.isLt;dsimp only[e,i];omega⟩,⟨d.2.val,by have:=d.2.isLt;dsimp only[e,i];omega⟩)∈ (O (by dsimp only[e,i];omega:n=n+j-(i.val-e.val)+1) T).1:=(aq _ T _).mpr D
   have hmem:J (cC e i (bB (gf A B (by omega)))) (⟨d.1.val,by have:=d.1.isLt;dsimp only[e,i];omega⟩,⟨d.2.val,by have:=d.2.isLt;dsimp only[e,i];omega⟩)∈ (a9 (gf A B (by omega)) (O (by dsimp only[e,i];omega) P) (O (by dsimp only[e,i];omega) T)).1:=ca (bR _ (aL ⟨_,hd',rfl⟩))
   convert hmem using 1
   exact al (ad (by simp only[J,bv,e,i];split_ifs<;>omega)) (ad (by simp only[J,bv,e,i];split_ifs<;>omega))
lemma gh {n:ℕ} (a:ℕ) (A:1<=a) (B:a+1 < n) (j:ℕ) (C:1<=j) (P:Tri (j+2)) (T:Tri n) (e:Fin (n+j)×Fin (n+j)) :e∈(bC a A B j P T).1->(e.1.val=a/\e.2.val=a+j+1)\/(a<=e.1.val/\e.2.val<=a+j+1/\¬(e.1.val=a/\e.2.val=a+j+1))\/(∃d∈T.1,e.1.val=(if d.1.val<=a then d.1.val else d.1.val+j)/\e.2.val=(if d.2.val<=a then d.2.val else d.2.val+j)):=by
 intro he;unfold bC at he;rw[dif_neg (by omega:j≠0)] at he;simp only[a9,aQ,bi,bc] at he;rcases he with rfl|(⟨x,i,rfl⟩|⟨x,i,rfl⟩)
 . left;exact⟨rfl,rfl⟩
 . right;left;have h2:=((O _ P).2.1 x i).2;have hlt:=x.2.isLt;simp only[J,bG];exact⟨by omega,by omega,fun⟨h0,hl⟩=>h2 ⟨by omega,by omega⟩⟩
 . right;right;refine⟨(⟨x.1.val,by have:=x.1.isLt;omega⟩,⟨x.2.val,by have:=x.2.isLt;omega⟩),(aq _ T x).mp i,?_,?_⟩<;>(simp only[J,bv];split_ifs<;>omega)
lemma fy {m0 m1 m2 m3 A C i B j:ℕ} (Q:o A C i B=o m0 m1 m2 m3+j) (a b:Fin (o A C i B)) (T:IsDiag (o A C i B) (a,b)) (U:b.val-a.val=j+1) (L:(A=m0+j/\C=m1/\i=m2/\B=m3/\1<=a.val/\b.val<=m0+j)\/(A=m0/\C=m1+j/\i=m2/\B=m3/\m0+2<=a.val/\b.val<=m0+(m1+j)+1)\/(A=m0/\C=m1/\i=m2+j/\B=m3/\m0+m1+3<=a.val/\b.val<=m0+m1+(m2+j)+2)\/(A=m0/\C=m1/\i=m2/\B=m3+j/\m0+m1+m2+4<=a.val/\b.val<=m0+m1+m2+(m3+j)+3)) :O (by unfold o at Q ⊢;omega) (aG a b (bB T) (am A C i B))=am m0 m1 m2 m3:=by
 apply aV;intro d hmem;have h1:=(aq _ _ d).mp hmem;simp only[aG,push,bO,bD,bc] at h1;obtain⟨⟨e,he,G⟩,E⟩:=h1;have N:=(ar he).2;have K:=aB G;have H:=aC G;simp only[J,bm] at K H;have D:IsDiag (o m0 m1 m2 m3) d:=⟨by have:=E.1;dsimp at this;exact this,fun⟨h0,hl⟩=>E.2 ⟨by dsimp;exact h0,by dsimp;unfold o at*;omega⟩⟩
 refine bd ⟨bp _,D,?_⟩;rcases L with ⟨rfl,rfl,rfl,rfl,ha,hb⟩|⟨rfl,rfl,rfl,rfl,ha,hb⟩|⟨rfl,rfl,rfl,rfl,ha,hb⟩|⟨rfl,rfl,rfl,rfl,ha,hb⟩<;>
  (rcases N.2 with ⟨x,y|y|y⟩|⟨x,y⟩|⟨x,y⟩<;>split_ifs at K H<;>omega)
lemma jY {m0 m1 m2 m3 j:ℕ} (a b:Fin (o (m0+j) m1 m2 m3)) (e:IsDiag (o (m0+j) m1 m2 m3) (a,b)) (ha:1<=a.val) (hb:b.val<=m0+j) (i:b.val-a.val=j+1) :O (by unfold o;omega) (aG a b (bB e) (am (m0+j) m1 m2 m3))=am m0 m1 m2 m3:=fy (by unfold o;omega) a b e i (ab ⟨rfl,rfl,rfl,rfl,ha,hb⟩)
lemma jZ {m0 m1 m2 m3 j:ℕ} (a b:Fin (o m0 (m1+j) m2 m3)) (e:IsDiag (o m0 (m1+j) m2 m3) (a,b)) (ha:m0+2<=a.val) (hb:b.val<=m0+(m1+j)+1) (i:b.val-a.val=j+1) :O (by unfold o;omega) (aG a b (bB e) (am m0 (m1+j) m2 m3))=am m0 m1 m2 m3:=fy (by unfold o;omega) a b e i (ac (ab ⟨rfl,rfl,rfl,rfl,ha,hb⟩))
lemma j0 {m0 m1 m2 m3 j:ℕ} (a b:Fin (o m0 m1 (m2+j) m3)) (e:IsDiag (o m0 m1 (m2+j) m3) (a,b)) (ha:m0+m1+3<=a.val) (hb:b.val<=m0+m1+(m2+j)+2) (i:b.val-a.val=j+1) :O (by unfold o;omega) (aG a b (bB e) (am m0 m1 (m2+j) m3))=am m0 m1 m2 m3:=fy (by unfold o;omega) a b e i (ac (ac (ab ⟨rfl,rfl,rfl,rfl,ha,hb⟩)))
lemma j1 {m0 m1 m2 m3 j:ℕ} (a b:Fin (o m0 m1 m2 (m3+j))) (e:IsDiag (o m0 m1 m2 (m3+j)) (a,b)) (ha:m0+m1+m2+4<=a.val) (hb:b.val<=m0+m1+m2+(m3+j)+3) (i:b.val-a.val=j+1) :O (by unfold o;omega) (aG a b (bB e) (am m0 m1 m2 (m3+j)))=am m0 m1 m2 m3:=fy (by unfold o;omega) a b e i (ac (ac (ac ⟨rfl,rfl,rfl,rfl,ha,hb⟩)))
abbrev bl:=List (Σ j:ℕ,Tri (j+2))
def aH (C:bl):ℕ:=(C.map (fun s=>s.1+1)).sum
def aa (C:bl):ℕ:=(C.map Sigma.fst).sum
@[simp] lemma eF:aa []=0:=rfl
@[simp] lemma c8 (s:Σ j:ℕ,Tri (j+2)) (C:bl) :
 aa (s::C)=s.1+aa C:=rfl
@[simp] lemma gi:aH []=0:=rfl
@[simp] lemma dU (s:Σ j:ℕ,Tri (j+2)) (C:bl) :
 aH (s::C)=s.1+1+aH C:=rfl
lemma j3 (e i:Tri 2):e=i:=by
 apply cN;have h1:e.1=∅:=eq_empty_iff_forall_notMem.mpr fun d A=>by
  have:=(e.2.1 d A).1;have:=d.2.isLt;omega
 have h2:i.1=∅:=eq_empty_iff_forall_notMem.mpr fun d A=>by
  have:=(i.2.1 d A).1;have:=d.2.isLt;omega
 rw[h1,h2]
lemma aP (C:bl):aH C=aa C+C.length:=by
 induction C with
 | nil=>simp
 | cons s C e=>simp only[dU,c8,bY] at e ⊢;omega
def aE:∀(C:bl) {n:ℕ} (lo:ℕ) (_hlo:1<=lo) (_hhi:lo+C.length < n),Tri n->Tri (n+aa C)
 | [],_,_,_,_,T=>T
 | ⟨j,P⟩::C,n,lo,hlo,hhi,T=>
  have hhi':(lo+1)+C.length < n:=by simp at hhi;omega
  let e:Tri (n+aa C):=aE C (lo+1) (by omega) hhi' T;O (by simp[aa];omega) (bC lo hlo (by omega) j P e)
lemma d8 (C:bl) {u v:ℕ} (h:u=v) (e:ℕ) (i:1<=e) (A:e+C.length < u) (B:e+C.length < v) (T:Tri u) :aE C e i B (O h T)=O (by omega) (aE C e i A T):=by subst h;rfl
lemma gj:∀(D:bl) {m:ℕ} (l:ℕ) (hl1:1<=l) (hl2:l+D.length < m) (X:Tri m) (a0 i:ℕ) (G:a0 < l) (H:i<=l+D.length) (e:i < m),(⟨a0,by omega⟩,⟨i,e⟩)∈X.1->∃y:ℕ,∃K:y < m+aa D,i<=y/\y<=l+aH D/\(⟨a0,by omega⟩,⟨y,K⟩)∈(aE D l hl1 hl2 X).1
 | [],m,l,_,_,X,a0,i,_,A,e,B=>⟨i,e,aw,by simpa[aH] using A,B⟩
 | ⟨j,P⟩::D,m,l,hl1,hl2,X,a0,i,G,A,e,B=>by
  obtain⟨y,L,Q,N,C⟩:=gj D (l+1) (by omega) (by simp at hl2;omega) X a0 i (by omega) (by simp at A;omega) e B
  have E:=h9 l hl1 (by simp at hl2;omega) j P _ C
  have hge':(⟨if a0<=l then a0 else a0+j,by simp only[c8];split_ifs<;>omega⟩,⟨if y<=l then y else y+j,by simp only[c8];split_ifs<;>omega⟩)∈ (aE (⟨j,P⟩::D) l hl1 hl2 X).1:=by dsimp only[aE];rw[aq];convert E using 1
  refine⟨if y<=l then y else y+j,by simp only[c8];split_ifs<;>omega,by split_ifs<;>omega,by simp only[dU];split_ifs<;>omega,?_⟩
  convert hge' using 1
  exact al (ad (by dsimp only;rw[ao (by omega)])) rfl
lemma eY:∀(D:bl) {m:ℕ} (l:ℕ) (hl1:1<=l) (hl2:l+D.length < m) (X:Tri m) {d:aK m},d∈X.1->(d.1.val<=l\/l+D.length<=d.1.val)->(d.2.val<=l\/l+D.length<=d.2.val)->(⟨if d.1.val<=l then d.1.val else d.1.val+aa D,by have:=d.1.isLt;split_ifs<;>omega⟩,⟨if d.2.val<=l then d.2.val else d.2.val+aa D,by have:=d.2.isLt;split_ifs<;>omega⟩)∈ (aE D l hl1 hl2 X).1
 | [],m,l,_,_,X,d,E,_,_=>by
  have N:(⟨if d.1.val<=l then d.1.val else d.1.val+aa [],by have:=d.1.isLt;simp only[eF];split_ifs<;>omega⟩,⟨if d.2.val<=l then d.2.val else d.2.val+aa [],by have:=d.2.isLt;simp only[eF];split_ifs<;>omega⟩)=d:=al (ad (by change (if d.1.val<=l then d.1.val else d.1.val+0)=d.1.val;split_ifs<;>omega)) (ad (by change (if d.2.val<=l then d.2.val else d.2.val+0)=d.2.val;split_ifs<;>omega))
  exact N.symm▸E
 | ⟨j,P⟩::D,m,l,hl1,hl2,X,d,E,h1,h2=>by
  simp only[bY] at hl2 h1 h2
  have K:D.length=0->aa D=0:=by cases D<;>simp
  have h1':d.1.val<=l+1\/(l+1)+D.length<=d.1.val:=by omega
  have h2':d.2.val<=l+1\/(l+1)+D.length<=d.2.val:=by omega
  have hm1:=eY D (l+1) (by omega) (by omega) X E h1' h2';have H:=h9 l hl1 (by omega) j P _ hm1;dsimp only[aE];rw[aq];convert H using 1;have A:∀x:ℕ,(x<=l\/l+(D.length+1)<=x)->(if x<=l then x else x+(j+aa D))=if (if x<=l+1 then x else x+aa D)<=l then if x<=l+1 then x else x+aa D else (if x<=l+1 then x else x+aa D)+j:=by
   intro x Q;rcases Q with G|hxr
   . have e:x<=l+1:=by omega
     simp[G,e]
   . by_cases B:D.length=0
     . have C:=K B;have i:¬(x<=l):=(by omega);by_cases e:x<=l+1
       . simp[i,e,C]
       . simp[i,e,C]
     . have i:¬(x<=l):=by omega
       have e:¬(x<=l+1):=(by omega);have L:¬(x+aa D<=l):=(by omega);simp[i,e,L];omega
  exact al (ad (by simp only[c8];exact A d.1.val h1)) (ad (by simp only[c8];exact A d.2.val h2))
lemma fz:∀(B i:bl) {Q E:ℕ} (A:ℕ) (H:1<=A) (h1:A+B.length < Q) (h2:A+i.length < E) (L:Tri Q) (K:Tri E) (g1:∀d∈L.1,¬(A<=d.1.val/\d.2.val<=A+B.length)) (g2:∀d∈K.1,¬(A<=d.1.val/\d.2.val<=A+i.length)) (hi:aH B=aH i) (a6:Q+aa B=E+aa i) (hw:O a6 (aE B A H h1 L)=aE i A H h2 K),B=i/\∃hn:Q=E,O hn L=K:=by
 intro B;induction B with
 | nil=>
  intro i Q E A H h1 h2 L K _ _ b3 a6 V;cases i with
  | nil=>simp only[eF,Nat.add_zero] at a6;exact⟨rfl,a6,V⟩
  | cons s i=>simp only[gi,dU] at b3;omega
 | cons s₁ B ih=>
  intro i Q E A H h1 h2 L K b6 bz b3 a6 V;cases i with
  | nil=>simp only[gi,dU] at b3;omega
  | cons s₂ i=>
   rcases s₁ with ⟨e,G⟩;rcases s₂ with ⟨U,N⟩;have a4:∀(j:ℕ) (P:Tri (j+2)) (C:bl) {n:ℕ} (hh:A+(⟨j,P⟩::C).length < n) (T:Tri n) (hx:∀d∈T.1,¬(A<=d.1.val/\d.2.val<=A+(⟨j,P⟩::C).length)) (y:ℕ) (h8:A+j+1 < y) (hg:y<=A+aH (⟨j,P⟩::C)),(⟨A,by omega⟩,⟨y,by have:=aP (⟨j,P⟩::C);omega⟩)∉ (aE (⟨j,P⟩::C) A H hh T).1:=by
    intro j P C n hh T hp y h8 hg hmem;have hv:=aP C;have hc:aH (⟨j,P⟩::C)=j+1+aH C:=dU ⟨j,P⟩ C;have h3:aa (⟨j,P⟩::C)=j+aa C:=c8 ⟨j,P⟩ C;have h0:(⟨j,P⟩::C).length=C.length+1:=bY;have Y:(⟨A,by omega⟩,⟨y,by omega⟩)∈ (bC A H (by omega) j P (aE C (A+1) (by omega) (by omega) T)).1:=by dsimp only[aE] at hmem;exact (aq _ _ _).mp hmem
    have b7:∃y':ℕ,∃h7:y' < n+aa C,A+2<=y'/\y'<=A+1+aH C/\(⟨A,by omega⟩,⟨y',h7⟩)∈ (aE C (A+1) (by omega) (by omega) T).1:=by
     by_cases c0:j=0
     . subst c0;unfold bC at Y;rw[dif_pos rfl,aq] at Y;refine⟨y,by omega,by omega,by omega,Y⟩
     . rcases gh A H (by omega) j (by omega) P _ _ Y with
        ⟨_,h2'⟩ | ⟨_,h2',_⟩ | ⟨d,hd,hd1,b5⟩
       . dsimp at h2';omega
       . dsimp at h2';omega
       . dsimp at hd1 b5;have a7:d.1.val=A:=by split_ifs at hd1<;>omega
         have c3:d.2.val=y-j:=by split_ifs at b5<;>omega
         refine⟨y-j,by omega,by omega,by omega,?_⟩
         convert hd using 1;exact al (ad a7.symm) (ad c3.symm)
    obtain⟨y',_,f2,f3,fc⟩:=b7;have bs:∀(D:bl) {m:ℕ} (l:ℕ) (hl1:1<=l) (hl2:l+D.length < m) (X:Tri m) (a0:ℕ) (e2:a0 < l) (hy:∀d∈X.1,¬(a0<=d.1.val/\d.2.val<=l+D.length)) (z:ℕ) (d0:a0+2<=z) (d1:z<=l+aH D),(⟨a0,by omega⟩,⟨z,by have:=aP D;omega⟩)∉(aE D l hl1 hl2 X).1:=by
     intro D;induction D with
     | nil=>intro m l _ _ X a0 e2 hX z d0 d1 hm;exact hX _ hm ⟨aw,by simp only[gi,List.length_nil] at d1 ⊢;omega⟩
     | cons s D f1=>
      intro m l hl1 hl2 X a0 e2 hX z d0 d1 hm;have hu:=aP D;have ht:aH (s::D)=s.1+1+aH D:=dU s D;have hq:(s::D).length=D.length+1:=bY;dsimp only[aE] at hm;rw[aq] at hm;by_cases hs0:s.1=0
      . unfold bC at hm;rw[dif_pos hs0,aq] at hm;exact f1 (l+1) (by omega) (by omega) X a0 (by omega) (fun d hd h=>hX d hd ⟨h.1,by omega⟩) z d0 (by omega) hm
      . rcases gh l hl1 (by omega) s.1 (by omega) s.2 _ _ hm with
         ⟨h1',_⟩ | ⟨h1',_,_⟩ | ⟨d,hd,hd1,b5⟩
        . dsimp at h1';omega
        . dsimp at h1';omega
        . dsimp at hd1 b5;have a7:d.1.val=a0:=by split_ifs at hd1<;>omega
          have cs:d.2.val<=l+1+aH D:=by split_ifs at b5<;>omega
          have d2:a0+2<=d.2.val:=by have:=(aE D _ _ _ X).2.1 d hd |>.1;omega
          exact f1 (l+1) (by omega) (by omega) X a0 (by omega) (fun d hd h=>hX d hd ⟨h.1,by omega⟩) d.2.val d2 cs (by convert hd using 1;exact al (ad a7.symm) rfl)
    exact bs C (A+1) (by omega) (by omega) T A (by omega) (fun d hd h=>hp d hd ⟨h.1,by omega⟩) y' f2 f3 fc
   have g0:=aP (⟨e,G⟩::B);have g3:=aP (⟨U,N⟩::i);have e6:aH (⟨e,G⟩::B)=e+1+aH B:=dU _ _;have e1:aH (⟨U,N⟩::i)=U+1+aH i:=dU _ _;have e3:aa (⟨e,G⟩::B)=e+aa B:=c8 _ _;have e0:aa (⟨U,N⟩::i)=U+aa i:=c8 _ _;have d4:(⟨e,G⟩::B).length=B.length+1:=bY;have d6:(⟨U,N⟩::i).length=i.length+1:=bY;have d5:e=U:=by
    by_contra h4;rcases Nat.lt_or_gt_of_ne h4 with hlt|hlt
    . have hm2:(⟨A,by omega⟩,⟨A+U+1,by omega⟩)∈
       (aE (⟨U,N⟩::i) A H h2 K).1:=by
       dsimp only[aE];rw[aq];exact gg A H (by omega) U (by omega) N _
      rw[←V,aq] at hm2;exact a4 e G B h1 L b6 (A+U+1) (by omega) (by omega) hm2
    . have hm1:(⟨A,by omega⟩,⟨A+e+1,by omega⟩)∈
       (aE (⟨e,G⟩::B) A H h1 L).1:=by
       dsimp only[aE];rw[aq];exact gg A H (by omega) e (by omega) G _
      have hm1':(⟨A,by omega⟩,⟨A+e+1,by omega⟩)∈ (aE (⟨U,N⟩::i) A H h2 K).1:=by rw[←V,aq];exact hm1
      exact a4 U N i h2 K bz (A+e+1) (by omega) (by omega) hm1'
   subst d5;have d3:G=N:=by
    by_cases c0:e=0
    . subst c0;exact j3 G N
    . have a5:∀{u v:ℕ} (h:u=v) (a b:Fin u) (b4:a.val+2<=b.val) (X:Tri u),
       bh (⟨a.val,by omega⟩:Fin v) ⟨b.val,by omega⟩ b4 (O h X)=bh a b b4 X:=by
       intro u v h _ _ _ _;subst h;rfl
      have hf:=hZ A H (by omega) e (by omega) G (aE B (A+1) (by omega) (by omega) L);have hs:=hZ A H (by omega) e (by omega) N (aE i (A+1) (by omega) (by omega) K);dsimp only[aE] at V;rw[ba] at V;have e5:=af (bh (⟨A,by omega⟩:Fin (E+aa (⟨e,N⟩::i))) ⟨A+e+1,by omega⟩ (by dsimp;omega)) V
      have hl1:=a5 (by omega:Q+aa B+e=E+aa (⟨e,N⟩::i)) (⟨A,by omega⟩:Fin (Q+aa B+e)) ⟨A+e+1,by omega⟩ (by dsimp;omega) (bC A H (by omega) e G (aE B (A+1) (by omega) (by omega) L))
      have he:=a5 (by omega:E+aa i+e=E+aa (⟨e,N⟩::i)) (⟨A,by omega⟩:Fin (E+aa i+e)) ⟨A+e+1,by omega⟩ (by dsimp;omega) (bC A H (by omega) e N (aE i (A+1) (by omega) (by omega) K))
      rw[hl1,he] at e5;have hpi':=af (O (by omega:A+e+1-A+1=e+2)) e5;rwa[hf,hs] at hpi'
   subst d3;have c1 :O (by omega:Q+aa B=E+aa i) (aE B (A+1) (by omega) (by omega) L)=aE i (A+1) (by omega) (by omega) K:=by
    dsimp only[aE] at V;rw[ba] at V;by_cases c0:e=0
    . subst c0;unfold bC at V;rw[dif_pos rfl,dif_pos rfl,ba,ba] at V;have c2:=af (O (by omega :
          E+aa (⟨0,G⟩::i)=E+aa i)) V
      rw[ba,ba,ce] at c2;exact c2
    . have b0:∀{u v:ℕ} (h:u=v) (a b:Fin u) (b4:a.val+2<=b.val) (X:Tri u),
       O (by omega:v-(b.val-a.val)+1=u-(b.val-a.val)+1) (aG (⟨a.val,by omega⟩:Fin v) ⟨b.val,by omega⟩ b4 (O h X))=aG a b b4 X:=by
       intro u v h _ _ _ _;subst h;rfl
      have h6:=eX A H (by omega) e (by omega) G (aE B (A+1) (by omega) (by omega) L);have hk:=eX A H (by omega) e (by omega) G (aE i (A+1) (by omega) (by omega) K);have e4:=af (fun X=>O (by omega :
          E+aa (⟨e,G⟩::i)-(A+e+1-A)+1=E+aa i)
          (aG (⟨A,by omega⟩:Fin (E+aa (⟨e,G⟩::i))) ⟨A+e+1,by omega⟩ (by dsimp;omega) X)) V
      have hl:O (by omega :
          E+aa (⟨e,G⟩::i)-(A+e+1-A)+1=E+aa i)
          (aG (⟨A,by omega⟩:Fin (E+aa (⟨e,G⟩::i))) ⟨A+e+1,by omega⟩ (by dsimp;omega) (O (by omega)
            (bC A H (by omega) e G (aE B (A+1) (by omega) (by omega) L))))=
          O (by omega:Q+aa B=E+aa i) (aE B (A+1) (by omega) (by omega) L):=by
          have h5:=b0 (by omega:Q+aa B+e=E+aa (⟨e,G⟩::i)) (⟨A,by omega⟩:Fin (Q+aa B+e)) ⟨A+e+1,by omega⟩ (by dsimp;omega) (bC A H (by omega) e G
            (aE B (A+1) (by omega) (by omega) L))
          have Z:=af (O (by omega :
              Q+aa B+e-(A+e+1-A)+1=E+aa i)) h5
          rw[ba] at Z;have h1o':=af (O (by omega:Q+aa B=E+aa i)) h6;rw[ba] at h1o';exact Z.trans h1o'
      have hr:O (by omega :
          E+aa (⟨e,G⟩::i)-(A+e+1-A)+1=E+aa i)
          (aG (⟨A,by omega⟩:Fin (E+aa (⟨e,G⟩::i))) ⟨A+e+1,by omega⟩ (by dsimp;omega) (O (by omega)
            (bC A H (by omega) e G (aE i (A+1) (by omega) (by omega) K))))=
          aE i (A+1) (by omega) (by omega) K:=by
          have hj:=b0 (by omega:E+aa i+e=E+aa (⟨e,G⟩::i)) (⟨A,by omega⟩:Fin (E+aa i+e)) ⟨A+e+1,by omega⟩ (by dsimp;omega) (bC A H (by omega) e G
            (aE i (A+1) (by omega) (by omega) K))
          have Z:=af (O (by omega :
              E+aa i+e-(A+e+1-A)+1=E+aa i)) hj
          rw[ba] at Z;exact Z.trans hk
      rw[hl,hr] at e4;exact e4
   obtain⟨hC,hn,hT⟩:=ih i (A+1) (by omega) (by omega) (by omega) L K (fun d hd h=>b6 d hd ⟨by omega,by omega⟩) (fun d hd h=>bz d hd ⟨by omega,by omega⟩) (by omega) (by omega) c1
   subst hC;exact⟨rfl,hn,hT⟩
noncomputable def fA:∀(span:ℕ) {n:ℕ} (lo:ℕ) (hlo:1<=lo) (hhi:lo+span < n) (T:Tri n),Σ C:bl,Σ' _hsteps:aH C=span,{T':Tri (n-aa C) //
   (∀d∈T'.1,¬(lo<=d.1.val/\d.2.val<=lo+C.length))/\
   O (by have:=aP C;omega)
    (aE C lo hlo (by have:=aP C;omega) T')=T}:=by
 intro span;induction span using Nat.strongRecOn with
 | ind span ih=>
  intro n lo hlo hhi T;by_cases h0:span=0
  . subst h0;refine⟨[],by simp[aH],⟨O (by simp[aa]) T,?_,?_⟩⟩
    . intro d hd ⟨h1,h2⟩;have:=(T.2.1 d hd).1;simp at h2;omega
    . simp[aE,O]
  . let S:bf ℕ:=(range (span+1)).filter
     (fun k=>2<=k/\∃h:lo+k < n,(⟨lo,by omega⟩,⟨lo+k,h⟩)∈T.1)
    by_cases hS:S.Nonempty
    . let G:=S.max' hS;have E:G∈S:=max'_mem S hS;have bz:G<=span:=Nat.lt_succ_iff.mp (bq.mp (ar E).1);have b7:2<=G:=(ar E).2.1;have Q:lo+G < n:=(by omega);have V:(⟨lo,by omega⟩,⟨lo+G,Q⟩)∈T.1:=by obtain⟨_,hm⟩:=(ar E).2.2;exact hm
      let j:ℕ:=G-1;let e:Fin n:=⟨lo,by omega⟩
      let i:Fin n:=⟨lo+G,Q⟩;have A:IsDiag n (e,i):=⟨by dsimp only[e,i];omega,by rintro⟨h0',_⟩;dsimp only[e] at h0';omega⟩
      let P:Tri (j+2):=O (by dsimp only[e,i,j];omega) (bh e i (bB A) T);let Z:Tri (n-j):=O (by dsimp only[e,i,j];omega) (aG e i (bB A) T);obtain⟨C,N,T',Y,U⟩:=ih (span-G) (by omega) (lo+1) (by omega) (by omega) Z;let C':bl:=⟨j,P⟩::C;have hadd':aa C'=j+aa C:=(by simp[C',aa]);have hsteps':aH C'=span:=(by simp[C',aH,j] at N ⊢;omega);have H:n-j-aa C=n-aa C':=(by rw[hadd'];omega);let T'':Tri (n-aa C'):=O H T';refine⟨C',hsteps',⟨T'',?_,?_⟩⟩
      . intro d hd ⟨hd1,a4⟩;have D:=(aq H T' d).mp hd;by_cases b0:d.1.val=lo
        . have bs:=(T''.2.1 d hd).1;obtain⟨y,_,c1,c0,b3⟩:=gj C (lo+1) (by omega) (by have:=aP C;omega) T' lo d.2.val (by omega) (by simp only[C',bY] at a4;omega) (by have:=d.2.isLt;omega) (by convert D using 1;exact al (ad (by dsimp;omega)) rfl);have a6:(⟨lo,by omega⟩,⟨y,by have:=aP C;omega⟩)∈Z.1:=by rw[←U,aq];exact b3
          have b5:=fp A T V;have a7:=(aq _ (aG e i (bB A) T) _).mp a6;have b6:J (cC e i (bB A)) (⟨lo,by dsimp only[e,i];omega⟩,⟨y,by dsimp only[e,i];omega⟩)∈T.1:=by
           have hin_gl':J (cC e i (bB A)) (⟨lo,by dsimp only[e,i];omega⟩,⟨y,by dsimp only[e,i];omega⟩)∈ (a9 A (bh e i (bB A) T) (aG e i (bB A) T)).1:=ca (bR _ (aL ⟨_,a7,rfl⟩))
           exact Eq.mp (af (fun X:Tri n=>
            J (cC e i (bB A)) (⟨lo,by dsimp only[e,i];omega⟩,⟨y,by dsimp only[e,i];omega⟩)∈X.1) b5) hin_gl'
          have b4:y+j-lo∈S:=by
           refine bd ⟨bq.mpr (by omega),by omega,by omega,?_⟩
           convert b6 using 1
           exact al (ad (by simp only[J,bv,e,i];rw[ao aw])) (ad (by simp only[J,bv,e,i];rw[aj (by omega)];omega))
          have:=le_max' S (y+j-lo) b4;omega
        . exact Y _ D ⟨by dsimp;omega,by dsimp only;simp only[C',bY] at a4;omega⟩
      . have a5:aE C (lo+1) (by omega) (by have:=aP C;omega) T''=
         O (by have:=aP C';rw[hadd'];omega) Z:=by
         dsimp only[T''];rw[d8 C H];have h1:=af (O (by have:=aP C';rw[hadd'];omega :
             n-j=n-aa C'+aa C)) U
         rw[ba] at h1;exact h1
        have b5:=fp A T V;dsimp only[C',aE];rw[a5];unfold bC;rw[dif_neg (by omega:j≠0),ba];have hcs':=aP C';refine Eq.trans ?_ b5;apply g5 (h₁:=by rw[hadd'];omega) (h₂:=rfl)
        intro d;simp only[a9,aQ,bi,bc,aq,P,Z];constructor
        . rintro (B|⟨x,hx,B⟩|⟨x,hx,B⟩)
          . left;have L:=aB B;have K:=aC B;dsimp only[e,i,j] at L K;exact al (ad (by dsimp only[e];omega)) (ad (by dsimp only[i];omega))
          . right;left;have L:=aB B;have K:=aC B;simp only[J,bG,e,i] at L K;refine⟨(⟨x.1.val,by have:=x.1.isLt;dsimp only[e,i,j] at*;omega⟩,⟨x.2.val,by have:=x.2.isLt;dsimp only[e,i,j] at*;omega⟩),hx,?_⟩
            exact al (ad (by simp only[J,bG,e];omega)) (ad (by simp only[J,bG,e];omega))
          . right;right;have L:=aB B;have K:=aC B;simp only[J,bv] at L K;refine⟨(⟨x.1.val,by have:=x.1.isLt;dsimp only[e,i,j,C'] at*;simp only[c8] at*;omega⟩,⟨x.2.val,by have:=x.2.isLt;dsimp only[e,i,j,C'] at*;simp only[c8] at*;omega⟩),hx,?_⟩
            exact al (ad (by simp only[J,bv,e,i];split_ifs at L ⊢<;>omega)) (ad (by simp only[J,bv,e,i];split_ifs at K ⊢<;>omega))
        . rintro (B|⟨x,hx,B⟩|⟨x,hx,B⟩)
          . left;have L:=aB B;have K:=aC B;dsimp only[e,i] at L K;exact al (ad (by dsimp;omega)) (ad (by dsimp only[j];omega))
          . right;left;have L:=aB B;have K:=aC B;simp only[J,bG,e,i] at L K;refine⟨(⟨x.1.val,by have:=x.1.isLt;dsimp only[e,i,j] at*;omega⟩,⟨x.2.val,by have:=x.2.isLt;dsimp only[e,i,j] at*;omega⟩),hx,?_⟩
            exact al (ad (by simp only[J,bG];omega)) (ad (by simp only[J,bG];omega))
          . right;right;have L:=aB B;have K:=aC B;simp only[J,bv,e,i] at L K;refine⟨(⟨x.1.val,by have:=x.1.isLt;dsimp only[e,i,j,C'] at*;simp only[c8] at*;omega⟩,⟨x.2.val,by have:=x.2.isLt;dsimp only[e,i,j,C'] at*;simp only[c8] at*;omega⟩),hx,?_⟩
            exact al (ad (by simp only[J,bv];split_ifs at L ⊢<;>omega)) (ad (by simp only[J,bv];split_ifs at K ⊢<;>omega))
    . let P0:Tri 2:=⟨∅,by
       refine⟨fun _ h=>be h (bE _),fun _ h=>be h (bE _),?_⟩
       intro d hd _;exfalso;have h1:=hd.1;have h2:=d.2.isLt;omega⟩
      obtain⟨C,N,T',Y,U⟩:=ih (span-1) (by omega) (lo+1) (by omega) (by omega) T;let C':bl:=⟨0,P0⟩::C;have hadd':aa C'=aa C:=(by simp[C',aa]);have hsteps':aH C'=span:=(by simp[C',aH] at N ⊢;omega);refine⟨C',hsteps',⟨O (by rw[hadd']) T',?_,?_⟩⟩
      . intro d hd ⟨hd1,a4⟩;have D:=(aq (by rw[hadd']) T' d).mp hd;by_cases b0:d.1.val=lo
        . have bs:d.1.val+2<=d.2.val:=(T'.2.1 _ D).1;obtain⟨y,_,c1,c0,b3⟩:=gj C (lo+1) (by omega) (by have:=aP C;omega) T' lo d.2.val (by omega) (by simp only[C',bY] at a4;omega) (by have:=d.2.isLt;omega) (by convert D using 1;exact al (ad (by dsimp;omega)) rfl);have a6:(⟨lo,by omega⟩,⟨y,by have:=aP C;omega⟩)∈T.1:=by rw[←U,aq];exact b3
          exact hS ⟨y-lo,bd ⟨bq.mpr (by omega),by omega,by omega,by convert a6 using 1;exact al rfl (ad (by dsimp;omega))⟩⟩
        . exact Y _ D ⟨by dsimp;omega,by dsimp only;simp only[C',bY] at a4;omega⟩
      . dsimp only[C',aE];unfold bC;rw[dif_pos rfl];rw[d8 C (by rw[hadd']),ba,ba,ba];exact U
lemma j4 {n j:ℕ} (V:3<=n) (a:ℕ) (A:1<=a) (C:a+1 < n) (P:Tri (j+2)) (i:Tri (n+j)) (e T:Tri n) (H:Fin (n+j)) (hH:H.val < a\/a+j+1 < H.val) (G:∀(Y:1<=j),O (by dsimp;omega) (aG (⟨a,by omega⟩:Fin (n+j)) ⟨a+j+1,by omega⟩ (by dsimp;omega) i)=e) (B:∀w:Fin (n+j),a < w.val->w.val < a+j+1->bj H w∈i.1/\(∀d∈i.1,(d.1=w\/d.2=w)↔d=bj H w)) (N:∀X:j=0,i=O (by omega) e) :(assoc (n+j)).dist i (bC a A C j P T)=j+(assoc n).dist e T:=by
 by_cases U:j=0
 . subst U;rw[N rfl];unfold bC;rw[dif_pos rfl];change (assoc n).dist e T=0+(assoc n).dist e T;omega
 . have K:1<=j:=by omega
   let D:Fin (n+j):=⟨a,by omega⟩
   let E:Fin (n+j):=⟨a+j+1,by omega⟩
   have Q:IsDiag (n+j) (D,E):=⟨by dsimp only[D,E];omega,by rintro⟨h0,_⟩;dsimp only[D] at h0;omega⟩
   have hmem:(D,E)∈(bC a A C j P T).1:=gg a A C j K P T;have L:=jN j V D E H Q (by dsimp only[D,E];omega) (by dsimp only[D,E];exact hH) i (bC a A C j P T) hmem B;rw[L,G K,eX a A C j K P T]
lemma j5 {N:ℕ} (hN:3<=N) (i:∀d:ℕ,Tri (N+d)) (A:∀d:ℕ,Fin (N+d)) (K hi:ℕ) (a7:1<=K) (b3:hi < N) (hH:∀d:ℕ,(A d).val < K\/hi+d < (A d).val) (Q:∀(d j:ℕ) (b0:1<=j) (a:ℕ) (X:K<=a) (V:a+1<=hi+d),O (by dsimp;omega) (aG (⟨a,by omega⟩:Fin (N+d+j)) ⟨a+j+1,by omega⟩ (by dsimp;omega)
    (O (by omega) (i (d+j))))=i d)
 (G:∀(d j:ℕ) (a:ℕ) (X:K<=a) (V:a+1<=hi+d),∀w:Fin (N+d+j),a < w.val->w.val < a+j+1->bj ⟨(A (d+j)).val,by have:=(A (d+j)).isLt;omega⟩ w∈ (O (by omega:N+(d+j)=N+d+j) (i (d+j))).1/\∀e∈(O (by omega:N+(d+j)=N+d+j) (i (d+j))).1,(e.1=w\/e.2=w)↔e=bj ⟨(A (d+j)).val,by have:=(A (d+j)).isLt;omega⟩ w) :
 ∀(C:bl) (a:ℕ) (H:K<=a) (U:a+C.length<=hi) (T:Tri N),(assoc (N+aa C)).dist (i (aa C)) (aE C a (by omega) (by omega) T)=aa C+(assoc N).dist (i 0) T:=by
 intro C;induction C with
 | nil=>intro a _ _ T;simp[aE]
 | cons s C ih=>
  rcases s with ⟨j,P⟩;intro a H U T;have ha2':(a+1)+C.length<=hi:=by simp at U;omega
  have a5:=ih (a+1) (by omega) ha2' T;let d:=aa C;have L:=j4 (n:=N+d) (j:=j) (by omega) a (by omega) (by omega) P (O (by omega) (i (d+j))) (i d) (aE C (a+1) (by omega) (by omega) T) ⟨(A (d+j)).val,by have:=(A (d+j)).isLt;omega⟩ (by rcases hH (d+j) with h|h<;>[left;right]<;>(dsimp;omega)) (fun a6=>Q d j a6 a H (by omega)) (G d j a H (by omega)) (fun a4=>by subst a4;simp[O])
  dsimp only[aE];have E:aa (⟨j,P⟩::C)=d+j:=by simp only[d,c8];omega
  have Z:∀(B D:ℕ) (hm:B=D) (Y:Tri (N+d+j)) (h1:N+d+j=N+B) (h2:N+D=N+d+j),(assoc (N+B)).dist (i B) (O h1 Y)=(assoc (N+d+j)).dist (O h2 (i D)) Y:=by intro B D hm Y h1 h2;subst hm;rw[←bk h2 (i B) (O h1 Y),ba,ce]
  rw[Z (aa (⟨j,P⟩::C)) (d+j) E _ _ (by omega),L,a5];omega
lemma fB {u v r:ℕ} (e:u=v) (a b:ℕ) (ha:a < u) (hb:b < u) (i:a+2<=b) (h1:v-(b-a)+1=r) (h2:u-(b-a)+1=r) (X:Tri u) :O h1 (aG (⟨a,by omega⟩:Fin v) ⟨b,by omega⟩ i (O e X))=O h2 (aG (⟨a,ha⟩:Fin u) ⟨b,hb⟩ i X):=by subst e;rfl
lemma fC {u v:ℕ} (i:u=v) (X:Tri u) (A:Fin v) (w:Fin v) (B:bj (⟨A.val,by omega⟩:Fin u) ⟨w.val,by omega⟩∈X.1/\∀d∈X.1,(d.1=⟨w.val,by omega⟩\/d.2=⟨w.val,by omega⟩)↔ d=bj (⟨A.val,by omega⟩:Fin u) ⟨w.val,by omega⟩) :bj A w∈(O i X).1/\∀e∈(O i X).1,(e.1=w\/e.2=w)↔e=bj A w:=by subst i;exact B
lemma j6 {x y m1 m2 m3:ℕ} (h:x=y) :O (by rw[h]) (am x m1 m2 m3)=am y m1 m2 m3:=by subst h;rfl
lemma j7 {m0 x y m2 m3:ℕ} (h:x=y) :O (by rw[h]) (am m0 x m2 m3)=am m0 y m2 m3:=by subst h;rfl
lemma j8 {m0 m1 x y m3:ℕ} (h:x=y) :O (by rw[h]) (am m0 m1 x m3)=am m0 m1 y m3:=by subst h;rfl
lemma j9 {m0 m1 m2 x y:ℕ} (h:x=y) :O (by rw[h]) (am m0 m1 m2 x)=am m0 m1 m2 y:=by subst h;rfl
lemma fD {m0 m1 m2 m3:ℕ} {D:ℕ->ℕ} (A:∀d,Tri (D d)) (i:∀d,D d=o m0 m1 m2 m3+d) (B:∀d,Fin (o m0 m1 m2 m3+d)) (L U:ℕ) (hL:1<=L) (hU:U < o m0 m1 m2 m3) (Q:∀d,(B d).val < L\/U+d < (B d).val) (V:∀(d j:ℕ) (b0:1<=j) (a:ℕ) (Y:L<=a) (X:a+1<=U+d),O (by dsimp;omega) (aG (⟨a,by omega⟩:Fin (o m0 m1 m2 m3+d+j)) ⟨a+j+1,by omega⟩ (by dsimp;omega)
    (O (by rw[i (d+j)];omega) (A (d+j))))=
  O (i d) (A d))
 (N:∀(d j a:ℕ) (Y:L<=a) (X:a+1<=U+d) (w:Fin (o m0 m1 m2 m3+d+j)),a < w.val->w.val < a+j+1->bj ⟨(B (d+j)).val,by have:=(B (d+j)).isLt;omega⟩ w∈ (O (by rw[i (d+j)];omega) (A (d+j))).1/\∀e∈(O (by rw[i (d+j)];omega) (A (d+j))).1,(e.1=w\/e.2=w)↔e=bj ⟨(B (d+j)).val,by have:=(B (d+j)).isLt;omega⟩ w)
 (C:bl) (a6:L+C.length<=U) (T:Tri (o m0 m1 m2 m3))
 (Z:O (i 0) (A 0)=am m0 m1 m2 m3)
 (E:o m0 m1 m2 m3+aa C=D (aa C)) :
 (assoc (D (aa C))).dist (A (aa C)) (O E (aE C L hL (by omega) T))=
 aa C+(assoc (o m0 m1 m2 m3)).dist (am m0 m1 m2 m3) T:=by
 let H (d:ℕ):Tri (o m0 m1 m2 m3+d):=O (i d) (A d);have h:=j5 (by unfold o;omega) H B L U hL hU Q (fun d j a7 a G K=>by dsimp only[H];rw[ba];exact V d j a7 a G K) (fun d j a G K w a5 a4=>by dsimp only[H];rw[ba];exact N d j a G K w a5 a4) C L aw a6 T
 have hL':(assoc (D (aa C))).dist (A (aa C)) (O E (aE C L hL (by omega) T))=(assoc (o m0 m1 m2 m3+aa C)).dist (H (aa C)) (aE C L hL (by omega) T):=by rw[←bk (i (aa C)),ba,ce]
 rw[hL',h];dsimp only[H];rw[Z]
lemma ka (m0 m1 m2 m3:ℕ) (C:bl) (B:1+C.length<=m0) (T:Tri (o m0 m1 m2 m3)) :(assoc (o (m0+aa C) m1 m2 m3)).dist (am (m0+aa C) m1 m2 m3) (O (by unfold o;omega) (aE C 1 aw (by unfold o;omega) T))=aa C+(assoc (o m0 m1 m2 m3)).dist (am m0 m1 m2 m3) T:=fD (fun d=>am (m0+d) m1 m2 m3) (fun _=>by unfold o;omega) (fun d=>⟨0,by unfold o;omega⟩) 1 m0 aw (by unfold o;omega) (fun _=>ab (by dsimp;omega)) (fun d j _ a i A=>by
   have e:O (by unfold o;omega:o (m0+(d+j)) m1 m2 m3=o m0 m1 m2 m3+d+j) (am (m0+(d+j)) m1 m2 m3)=O (by unfold o;omega:o (m0+d+j) m1 m2 m3=o m0 m1 m2 m3+d+j) (am (m0+d+j) m1 m2 m3):=by rw[←j6 (Nat.add_assoc m0 d j).symm,ba]
   rw[e,fB (by unfold o;omega) a (a+j+1) (by unfold o;omega) (by unfold o;omega) (by omega) _ (by unfold o;omega)];rw[←jY (m0:=m0+d) (m1:=m1) (m2:=m2) (m3:=m3) (j:=j) ⟨a,by unfold o;omega⟩ ⟨a+j+1,by unfold o;omega⟩ ⟨by dsimp;omega,by rintro⟨h0,_⟩;dsimp only at h0;omega⟩ i (by dsimp;omega) (by dsimp;omega),ba])
  (fun d j a i A w E D=>fC (by unfold o;omega) (am (m0+(d+j)) m1 m2 m3) _ w (jO (m0:=m0+(d+j)) (m1:=m1) (m2:=m2) (m3:=m3) ⟨w.val,by have:=w.isLt;unfold o at*;omega⟩ (by dsimp;omega) (by dsimp;omega)))
  C B T rfl (by unfold o;omega)
lemma kb (m0 m1 m2 m3:ℕ) (C:bl) (D:C.length+1<=m1) (T:Tri (o m0 m1 m2 m3)) :(assoc (o m0 (m1+aa C) m2 m3)).dist (am m0 (m1+aa C) m2 m3) (O (by unfold o;omega) (aE C (m0+2) (by omega) (by unfold o;omega) T))=aa C+(assoc (o m0 m1 m2 m3)).dist (am m0 m1 m2 m3) T:=fD (fun d=>am m0 (m1+d) m2 m3) (fun _=>by unfold o;omega) (fun d=>⟨m0+(m1+d)+2,by unfold o;omega⟩) (m0+2) (m0+m1+1) (by omega) (by unfold o;omega) (fun _=>ac (by dsimp;omega)) (fun d j _ a i A=>by
   have e:O (by unfold o;omega:o m0 (m1+(d+j)) m2 m3=o m0 m1 m2 m3+d+j) (am m0 (m1+(d+j)) m2 m3)=O (by unfold o;omega:o m0 (m1+d+j) m2 m3=o m0 m1 m2 m3+d+j) (am m0 (m1+d+j) m2 m3):=by rw[←j7 (Nat.add_assoc m1 d j).symm,ba]
   rw[e,fB (by unfold o;omega) a (a+j+1) (by unfold o;omega) (by unfold o;omega) (by omega) _ (by unfold o;omega)];rw[←jZ (m0:=m0) (m1:=m1+d) (m2:=m2) (m3:=m3) (j:=j) ⟨a,by unfold o;omega⟩ ⟨a+j+1,by unfold o;omega⟩ ⟨by dsimp;omega,by rintro⟨h0,_⟩;dsimp only at h0;omega⟩ i (by dsimp;omega) (by dsimp;omega),ba])
  (fun d j a i A w E B=>fC (by unfold o;omega) (am m0 (m1+(d+j)) m2 m3) _ w (jP (m0:=m0) (m1:=m1+(d+j)) (m2:=m2) (m3:=m3) ⟨w.val,by have:=w.isLt;unfold o at*;omega⟩ (by dsimp;omega) (by dsimp;omega)))
  C (by omega) T rfl (by unfold o;omega)
lemma kd (m0 m1 m2 m3:ℕ) (C:bl) (D:C.length+1<=m2) (T:Tri (o m0 m1 m2 m3)) :(assoc (o m0 m1 (m2+aa C) m3)).dist (am m0 m1 (m2+aa C) m3) (O (by unfold o;omega) (aE C (m0+m1+3) (by omega) (by unfold o;omega) T))=aa C+(assoc (o m0 m1 m2 m3)).dist (am m0 m1 m2 m3) T:=fD (fun d=>am m0 m1 (m2+d) m3) (fun _=>by unfold o;omega) (fun d=>⟨m0+m1+2,by unfold o;omega⟩) (m0+m1+3) (m0+m1+m2+2) (by omega) (by unfold o;omega) (fun _=>ab (by dsimp;omega)) (fun d j _ a i A=>by
   have e:O (by unfold o;omega:o m0 m1 (m2+(d+j)) m3=o m0 m1 m2 m3+d+j) (am m0 m1 (m2+(d+j)) m3)=O (by unfold o;omega:o m0 m1 (m2+d+j) m3=o m0 m1 m2 m3+d+j) (am m0 m1 (m2+d+j) m3):=by rw[←j8 (Nat.add_assoc m2 d j).symm,ba]
   rw[e,fB (by unfold o;omega) a (a+j+1) (by unfold o;omega) (by unfold o;omega) (by omega) _ (by unfold o;omega)];rw[←j0 (m0:=m0) (m1:=m1) (m2:=m2+d) (m3:=m3) (j:=j) ⟨a,by unfold o;omega⟩ ⟨a+j+1,by unfold o;omega⟩ ⟨by dsimp;omega,by rintro⟨h0,_⟩;dsimp only at h0;omega⟩ i (by dsimp;omega) (by dsimp;omega),ba])
  (fun d j a i A w E B=>fC (by unfold o;omega) (am m0 m1 (m2+(d+j)) m3) _ w (jQ (m0:=m0) (m1:=m1) (m2:=m2+(d+j)) (m3:=m3) ⟨w.val,by have:=w.isLt;unfold o at*;omega⟩ (by dsimp;omega) (by dsimp;omega)))
  C (by omega) T rfl (by unfold o;omega)
lemma ke (m0 m1 m2 m3:ℕ) (C:bl) (D:C.length+1<=m3) (T:Tri (o m0 m1 m2 m3)) :(assoc (o m0 m1 m2 (m3+aa C))).dist (am m0 m1 m2 (m3+aa C)) (O (by unfold o;omega) (aE C (m0+m1+m2+4) (by omega) (by unfold o;omega) T))=aa C+(assoc (o m0 m1 m2 m3)).dist (am m0 m1 m2 m3) T:=fD (fun d=>am m0 m1 m2 (m3+d)) (fun _=>by unfold o;omega) (fun d=>⟨0,by unfold o;omega⟩) (m0+m1+m2+4) (m0+m1+m2+m3+3) (by omega) (by unfold o;omega) (fun _=>ab (by dsimp;omega)) (fun d j _ a i A=>by
   have e:O (by unfold o;omega:o m0 m1 m2 (m3+(d+j))=o m0 m1 m2 m3+d+j) (am m0 m1 m2 (m3+(d+j)))=O (by unfold o;omega:o m0 m1 m2 (m3+d+j)=o m0 m1 m2 m3+d+j) (am m0 m1 m2 (m3+d+j)):=by rw[←j9 (Nat.add_assoc m3 d j).symm,ba]
   rw[e,fB (by unfold o;omega) a (a+j+1) (by unfold o;omega) (by unfold o;omega) (by omega) _ (by unfold o;omega)];rw[←j1 (m0:=m0) (m1:=m1) (m2:=m2) (m3:=m3+d) (j:=j) ⟨a,by unfold o;omega⟩ ⟨a+j+1,by unfold o;omega⟩ ⟨by dsimp;omega,by rintro⟨h0,_⟩;dsimp only at h0;omega⟩ i (by dsimp;omega) (by dsimp;omega),ba])
  (fun d j a i A w E B=>fC (by unfold o;omega) (am m0 m1 m2 (m3+(d+j))) _ w (jR (m0:=m0) (m1:=m1) (m2:=m2) (m3:=m3+(d+j)) ⟨w.val,by have:=w.isLt;unfold o at*;omega⟩ (by dsimp;omega) (by dsimp;omega)))
  C (by omega) T rfl (by unfold o;omega)
structure IsAllEar (m0 m1 m2 m3:ℕ) (T:Tri (o m0 m1 m2 m3)):Prop where
 hm0:1<=m0
 hm1:1<=m1
 hm2:1<=m2
 hm3:1<=m3
 he0:(⟨1,by unfold o;omega⟩,⟨o m0 m1 m2 m3-1,by unfold o;omega⟩)∈T.1
 he1:(⟨m0,by unfold o;omega⟩,⟨m0+2,by unfold o;omega⟩)∈T.1
 he2:(⟨m0+m1+1,by unfold o;omega⟩,⟨m0+m1+3,by unfold o;omega⟩)∈T.1
 he3:(⟨m0+m1+m2+2,by unfold o;omega⟩,⟨m0+m1+m2+4,by unfold o;omega⟩)∈T.1
def gk (m0 m1 m2 m3:ℕ) (T:Tri (o m0 m1 m2 m3)):Prop:=∀d∈T.1,¬(1<=d.1.val/\d.2.val<=m0)/\¬(m0+2<=d.1.val/\d.2.val<=m0+m1+1)/\¬(m0+m1+3<=d.1.val/\d.2.val<=m0+m1+m2+2)/\¬(m0+m1+m2+4<=d.1.val/\d.2.val<=m0+m1+m2+m3+3)
def dL (r0 r1 r2 r3:ℕ) (T:Tri (o r0 r1 r2 r3)):Prop:=IsAllEar r0 r1 r2 r3 T/\gk r0 r1 r2 r3 T
lemma kf (m0 m1 m2 m3:ℕ) (hm3:1<=m3) (U:Tri (o m0 m1 m2 m3)) :IsAllEar (m0+2) (m1+2) (m2+2) (m3+2) (dj m0 m1 m2 m3 hm3 U):=by
 obtain⟨h0,h1,h2,h3⟩:=jW m0 m1 m2 m3 hm3 U;refine⟨by omega,by omega,by omega,by omega,h0,?_,?_,?_⟩
 . convert h1 using 1
 . convert h2 using 1;exact al (ad (by dsimp;omega)) (ad (by dsimp;omega))
 . convert h3 using 1;exact al (ad (by dsimp;omega)) (ad (by dsimp;omega))
lemma gl {m0 m1 m2 m3:ℕ} {T:Tri (o m0 m1 m2 m3)} (h:IsAllEar m0 m1 m2 m3 T) {d:Fin (o m0 m1 m2 m3)×Fin (o m0 m1 m2 m3)} (D:d∈T.1) :d.1.val≠0/\d.1.val≠m0+1/\d.1.val≠m0+m1+2/\d.1.val≠m0+m1+m2+3/\d.2.val≠0/\d.2.val≠m0+1/\d.2.val≠m0+m1+2/\d.2.val≠m0+m1+m2+3:=by obtain⟨hm0,hm1,hm2,hm3,he0,he1,he2,he3⟩:=h;have e:=T.2.1 d D;have h12:d.1.val+2<=d.2.val:=e.1;have E:¬(d.1.val=0/\d.2.val+1=o m0 m1 m2 m3):=e.2;have G:d.2.val < o m0 m1 m2 m3:=d.2.isLt;have A:=T.2.2.1 d D _ he0;have i:=T.2.2.1 d D _ he1;have C:=T.2.2.1 d D _ he2;have B:=T.2.2.1 d D _ he3;simp only[Crosses,au,not_or,not_and_or,not_lt] at A i C B;unfold o at E G A i C B;refine⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
lemma eG:∀(D:bl) {m:ℕ} (l:ℕ) (hl1:1<=l) (hl2:l+D.length < m) (X:Tri m) (a b:ℕ) (ha:a < m+aa D) (hb:b < m+aa D) (b3:a<=l\/l+aH D<=a) (b4:b<=l\/l+aH D<=b) (a4:a < l\/l+aH D < b),(⟨a,ha⟩,⟨b,hb⟩)∈(aE D l hl1 hl2 X).1->(⟨if a<=l then a else a-aa D,by have:=aP D;split_ifs<;>omega⟩,⟨if b<=l then b else b-aa D,by have:=aP D;split_ifs<;>omega⟩)∈X.1
 | [],m,l,_,_,X,a,b,ha,hb,_,_,_,B=>by
  have Y:(⟨if a<=l then a else a-aa [],by simp only[eF] at ha ⊢;split_ifs<;>omega⟩,⟨if b<=l then b else b-aa [],by simp only[eF] at hb ⊢;split_ifs<;>omega⟩)=((⟨a,ha⟩,⟨b,hb⟩):Fin (m+aa [])×Fin (m+aa [])):=al (ad (by change (if a<=l then a else a-0)=a;split_ifs<;>omega)) (ad (by change (if b<=l then b else b-0)=b;split_ifs<;>omega))
  exact Y.symm▸B
 | ⟨j,P⟩::D,m,l,hl1,hl2,X,a,b,ha,hb,h1,h2,N,B=>by
  have a6:=aP D
  have Z:aH (⟨j,P⟩::D)=j+1+aH D:=dU _ _
  have A:aa (⟨j,P⟩::D)=j+aa D:=c8 _ _
  have Q:(⟨j,P⟩::D).length=D.length+1:=bY
  have V:D.length=0->aa D=0/\aH D=0:=by cases D<;>simp
  dsimp only[aE] at B;rw[aq] at B;have H:∃a' b':ℕ,∃ha':a' < m+aa D,∃hb':b' < m+aa D,a'=(if a<=l then a else a-j)/\b'=(if b<=l then b else b-j)/\(⟨a',ha'⟩,⟨b',hb'⟩)∈(aE D (l+1) (by omega) (by omega) X).1:=by
   by_cases T:j=0
   . subst T;unfold bC at B;rw[dif_pos rfl,aq] at B;exact⟨a,b,by omega,by omega,by split_ifs<;>omega,by split_ifs<;>omega,B⟩
   . rcases gh l hl1 (by omega) j (by omega) P _ _ B with
      ⟨h1',h2'⟩ | ⟨h1',h2',_⟩ | ⟨d,hd,hd1,K⟩
     . dsimp only at h1' h2';omega
     . dsimp only at h1' h2';omega
     . dsimp only at hd1 K;refine⟨d.1.val,d.2.val,d.1.isLt,d.2.isLt,?_,?_,hd⟩
       . split_ifs at hd1 ⊢<;>omega
       . split_ifs at K ⊢<;>omega
  obtain⟨a',b',ha',hb',i,e,hm'⟩:=H;have h1':a'<=l+1\/l+1+aH D<=a':=by rcases h1 with b0|h1r<;>split_ifs at i<;>omega
  have h2':b'<=l+1\/l+1+aH D<=b':=by rcases h2 with b5|h2r<;>split_ifs at e<;>omega
  have hout':a' < l+1\/l+1+aH D < b':=by
   rcases N with hl|hr
   . left;split_ifs at i<;>omega
   . right;split_ifs at e<;>omega
  have L:=eG D (l+1) (by omega) (by omega) X a' b' ha' hb' h1' h2' hout' hm';convert L using 1;have C:∀x x':ℕ,(x<=l\/l+(j+1+aH D)<=x)->x'=(if x<=l then x else x-j)->(if x<=l then x else x-(j+aa D))=if x'<=l+1 then x' else x'-aa D:=by
   intro x x' hx E;rcases hx with U|hxr
   . rw[ao U] at E ⊢;subst E;rw[ao (by omega)]
   . rw[aj (by omega)] at E ⊢;by_cases G:D.length=0
     . obtain⟨a7,a5⟩:=V G;split_ifs<;>omega
     . rw[aj (by omega)];omega
  exact al (ad (by dsimp only;rw[A];exact C a a' (by omega) i)) (ad (by dsimp only;rw[A];exact C b b' (by omega) e))
lemma dE:∀(D:bl) {m:ℕ} (l:ℕ) (hl1:1<=l) (hl2:l+D.length < m) (X:Tri m) (u v:ℕ) (B:v < l),(∀d∈X.1,¬(u<=d.1.val/\d.2.val<=v))->∀e∈(aE D l hl1 hl2 X).1,¬(u<=e.1.val/\e.2.val<=v):=by intro D m l hl1 hl2 X u v hv A e he ⟨he1,he2⟩;have h12:=((aE D l hl1 hl2 X).2.1 e he).1;have i:=eG D l hl1 hl2 X e.1.val e.2.val e.1.isLt e.2.isLt (ab (by omega)) (ab (by omega)) (ab (by omega)) he;exact A _ i ⟨by dsimp only;rw[ao (by omega)];exact he1,by dsimp only;rw[ao (by omega)];exact he2⟩
def co {r0 r1 r2 r3:ℕ} (C0 C1 C2 C3:bl) (h0:C0.length+1<=r0) (h1:C1.length+1<=r1) (h2:C2.length+1<=r2) (h3:C3.length+1<=r3) (T:Tri (o r0 r1 r2 r3)) :Tri (o (r0+aa C0) (r1+aa C1) (r2+aa C2) (r3+aa C3)):=
 let T3:Tri (o r0 r1 r2 (r3+aa C3)):=
  O (by unfold o;omega) (aE C3 (r0+r1+r2+4) (by omega) (by unfold o;omega) T)
 let T2:Tri (o r0 r1 (r2+aa C2) (r3+aa C3)):=
  O (by unfold o;omega) (aE C2 (r0+r1+3) (by omega) (by unfold o;omega) T3)
 let T1:Tri (o r0 (r1+aa C1) (r2+aa C2) (r3+aa C3)):=
  O (by unfold o;omega) (aE C1 (r0+2) (by omega) (by unfold o;omega) T2)
 O (by unfold o;omega) (aE C0 1 aw (by unfold o;omega) T1)
lemma fE {E G i A:ℕ} (B e C D:bl) (h0:B.length+1<=E) (h1:e.length+1<=G) (h2:C.length+1<=i) (h3:D.length+1<=A) (T:Tri (o E G i A)) :(assoc (o (E+aa B) (G+aa e) (i+aa C) (A+aa D))).dist (am (E+aa B) (G+aa e) (i+aa C) (A+aa D)) (co B e C D h0 h1 h2 h3 T)=aa B+aa e+aa C+aa D+(assoc (o E G i A)).dist (am E G i A) T:=by unfold co;rw[ka _ _ _ _ B (by omega),kb _ _ _ _ e h1,kd _ _ _ _ C h2,ke _ _ _ _ D h3];omega
lemma kg {A B G K:ℕ} (C0 V Q N U L H D:bl) (hl0:C0.length+1=A) (hl1:V.length+1=B) (hl2:Q.length+1=G) (hl3:N.length+1=K) (d4:U.length+1=A) (d5:L.length+1=B) (d6:H.length+1=G) (e0:D.length+1=K) (hs0:aH C0=aH U) (hs1:aH V=aH L) (hs2:aH Q=aH H) (hs3:aH N=aH D) (T T':Tri (o A B G K)) (b7:gk A B G K T) (Z:gk A B G K T') (d1:o (A+aa C0) (B+aa V) (G+aa Q) (K+aa N)=o (A+aa U) (B+aa L) (G+aa H) (K+aa D)) (cs:O d1 (co C0 V Q N (by omega) (by omega) (by omega) (by omega) T)=co U L H D (by omega) (by omega) (by omega) (by omega) T') :C0=U/\V=L/\Q=H/\N=D/\T=T':=by
 have e6:aa C0=aa U:=by have:=aP C0;have:=aP U;omega
 have e1:aa V=aa L:=by have:=aP V;have:=aP L;omega
 have f1:aa Q=aa H:=by have:=aP Q;have:=aP H;omega
 have e3:aa N=aa D:=by have:=aP N;have:=aP D;omega
 let T3:=O (by unfold o;omega:o A B G K+aa N=o A B G (K+aa N))
  (aE N (A+B+G+4) (by omega) (by unfold o;omega) T)
 let T2:=O (by unfold o;omega:o A B G (K+aa N)+aa Q=
     o A B (G+aa Q) (K+aa N))
     (aE Q (A+B+3) (by omega) (by unfold o;omega) T3)
 let T1:=O (by unfold o;omega:o A B (G+aa Q) (K+aa N)+aa V=
     o A (B+aa V) (G+aa Q) (K+aa N))
     (aE V (A+2) (by omega) (by unfold o;omega) T2)
 let T3':=O (by unfold o;omega:o A B G K+aa D=o A B G (K+aa D))
  (aE D (A+B+G+4) (by omega) (by unfold o;omega) T')
 let T2':=O (by unfold o;omega:o A B G (K+aa D)+aa H=
     o A B (G+aa H) (K+aa D))
     (aE H (A+B+3) (by omega) (by unfold o;omega) T3')
 let T1':=O (by unfold o;omega:o A B (G+aa H) (K+aa D)+aa L=
     o A (B+aa L) (G+aa H) (K+aa D))
     (aE L (A+2) (by omega) (by unfold o;omega) T2')
 have i:∀{u v:ℕ} (h:u=v) (X:Tri u) (a b:ℕ),(∀d∈X.1,¬(a<=d.1.val/\d.2.val<=b))->∀e∈(O h X).1,¬(a<=e.1.val/\e.2.val<=b):=by intro u v h X a b d3 e he;exact d3 _ ((aq h X e).mp he)
 have bs:∀d∈T3.1,¬(A+B+3<=d.1.val/\d.2.val<=A+B+G+2):=i _ _ _ _ (dE N _ _ _ T _ _ (by omega) (fun d E=>(b7 d E).2.2.1));have c2:∀d∈T3.1,¬(A+2<=d.1.val/\d.2.val<=A+B+1):=i _ _ _ _ (dE N _ _ _ T _ _ (by omega) (fun d E=>(b7 d E).2.1));have bz:∀d∈T3.1,¬(1<=d.1.val/\d.2.val<=A):=i _ _ _ _ (dE N _ _ _ T _ _ (by omega) (fun d E=>(b7 d E).1));have c1:∀d∈T2.1,¬(A+2<=d.1.val/\d.2.val<=A+B+1):=i _ _ _ _ (dE Q _ _ _ T3 _ _ (by omega) c2);have c0:∀d∈T2.1,¬(1<=d.1.val/\d.2.val<=A):=i _ _ _ _ (dE Q _ _ _ T3 _ _ (by omega) bz);have c3:∀d∈T1.1,¬(1<=d.1.val/\d.2.val<=A):=i _ _ _ _ (dE V _ _ _ T2 _ _ (by omega) c0);have b4:∀d∈T3'.1,¬(A+B+3<=d.1.val/\d.2.val<=A+B+G+2):=i _ _ _ _ (dE D _ _ _ T' _ _ (by omega) (fun d E=>(Z d E).2.2.1));have b6:∀d∈T3'.1,¬(A+2<=d.1.val/\d.2.val<=A+B+1):=i _ _ _ _ (dE D _ _ _ T' _ _ (by omega) (fun d E=>(Z d E).2.1));have a4:∀d∈T3'.1,¬(1<=d.1.val/\d.2.val<=A):=i _ _ _ _ (dE D _ _ _ T' _ _ (by omega) (fun d E=>(Z d E).1));have a7:∀d∈T2'.1,¬(A+2<=d.1.val/\d.2.val<=A+B+1):=i _ _ _ _ (dE H _ _ _ T3' _ _ (by omega) b6);have a6:∀d∈T2'.1,¬(1<=d.1.val/\d.2.val<=A):=i _ _ _ _ (dE H _ _ _ T3' _ _ (by omega) a4);have b0:∀d∈T1'.1,¬(1<=d.1.val/\d.2.val<=A):=i _ _ _ _ (dE L _ _ _ T2' _ _ (by omega) a6);have C:∀{a b c:ℕ} (h1:a=c) (h2:b=c) (X:Tri a) (Y:Tri b),O h1 X=O h2 Y->O (h1.trans h2.symm) X=Y:=by intro a b c h1 h2 X Y h;subst h1;subst h2;exact h
 dsimp only[co] at cs;rw[ba] at cs;have d0:=C _ _ _ _ cs;obtain⟨rfl,e2,b3⟩:=fz C0 U 1 aw (by unfold o;omega) (by unfold o;omega) T1 T1' (fun d E h=>c3 d E ⟨h.1,by omega⟩) (fun d E h=>b0 d E ⟨h.1,by omega⟩) hs0 (by unfold o;omega) d0
 dsimp only[T1,T1'] at b3;rw[ba] at b3;have heq1':=C _ _ _ _ b3;obtain⟨rfl,f2,b5⟩:=fz V L (A+2) (by omega) (by unfold o;omega) (by unfold o;omega) T2 T2' (fun d E h=>c1 d E ⟨h.1,by omega⟩) (fun d E h=>a7 d E ⟨h.1,by omega⟩) hs1 (by unfold o;omega) heq1'
 dsimp only[T2,T2'] at b5;rw[ba] at b5;have heq2':=C _ _ _ _ b5;obtain⟨rfl,e4,a5⟩:=fz Q H (A+B+3) (by omega) (by unfold o;omega) (by unfold o;omega) T3 T3' (fun d E h=>bs d E ⟨h.1,by omega⟩) (fun d E h=>b4 d E ⟨h.1,by omega⟩) hs2 (by unfold o;omega) heq2'
 dsimp only[T3,T3'] at a5;rw[ba] at a5;have heq3':=C _ _ _ _ a5;obtain⟨rfl,e5,d2⟩:=fz N D (A+B+G+4) (by omega) (by unfold o;omega) (by unfold o;omega) T T' (fun d E h=>(b7 d E).2.2.2 ⟨h.1,by omega⟩) (fun d E h=>(Z d E).2.2.2 ⟨h.1,by omega⟩) hs3 (by unfold o;omega) heq3'
 exact⟨rfl,rfl,rfl,rfl,d2⟩
def c9 (d:ℕ):Tri (d+2):=if hd:d=0 then ⟨∅,fun _ h=>be h (bE _),fun _ h=>be h (bE _),fun e he _=>by exfalso;have:=he.1;have:=e.2.isLt;omega⟩ else br (d+2) (by omega)
def eH {m0 m1 m2 m3:ℕ} (hm0:2<=m0) (hm1:2<=m1) (hm2:2<=m2) (hm3:2<=m3) (d0 d1 d2 d3:ℕ) (U:Tri (o m0 m1 m2 m3)) :Tri (o (m0+d0) (m1+d1) (m2+d2) (m3+d3)):=O (by simp only[c8,eF,Nat.add_zero]) (co [⟨d0,c9 d0⟩] [⟨d1,c9 d1⟩] [⟨d2,c9 d2⟩] [⟨d3,c9 d3⟩]
   (by simpa using hm0) (by simpa using hm1) (by simpa using hm2) (by simpa using hm3) U)
lemma kh {m0 m1 m2 m3:ℕ} (hm0:2<=m0) (hm1:2<=m1) (hm2:2<=m2) (hm3:2<=m3) (i B A e:ℕ) (U:Tri (o m0 m1 m2 m3)) :(assoc (o (m0+i) (m1+B) (m2+A) (m3+e))).dist (am (m0+i) (m1+B) (m2+A) (m3+e)) (eH hm0 hm1 hm2 hm3 i B A e U)=i+B+A+e+(assoc (o m0 m1 m2 m3)).dist (am m0 m1 m2 m3) U:=by
 unfold eH;have h:=fE [⟨i,c9 i⟩] [⟨B,c9 B⟩] [⟨A,c9 A⟩] [⟨e,c9 e⟩] (by simpa using hm0) (by simpa using hm1) (by simpa using hm2) (by simpa using hm3) U;have h0:aa [⟨i,c9 i⟩]=i:=by simp
 have h1:aa [⟨B,c9 B⟩]=B:=by simp
 have h2:aa [⟨A,c9 A⟩]=A:=by simp
 have h3:aa [⟨e,c9 e⟩]=e:=by simp
 have C:∀(a0 a1 a2 a3 E b1 b2 H:ℕ) (K:a0=E) (D:a1=b1) (G:a2=b2) (L:a3=H) (X:Tri (o a0 a1 a2 a3)),(assoc (o E b1 b2 H)).dist (am E b1 b2 H) (O (by subst K;subst D;subst G;subst L;rfl) X)=(assoc (o a0 a1 a2 a3)).dist (am a0 a1 a2 a3) X:=by intro _ _ _ _ _ _ _ _ K D G L _;subst K;subst D;subst G;subst L;rfl
 rw[C _ _ _ _ _ _ _ _ (by rw[h0]) (by rw[h1]) (by rw[h2]) (by rw[h3]),h,h0,h1,h2,h3]
lemma ki {n:ℕ} (a:ℕ) (A:1<=a) (B:a+1 < n) (j:ℕ) (P:Tri (j+2)) {i e:Tri n} (h:bC a A B j P i=bC a A B j P e):i=e:=by
 by_cases C:j=0
 . subst C;unfold bC at h;rw[dif_pos rfl,dif_pos rfl] at h;exact h
 . have h1:=eX a A B j (by omega) P i;have h2:=eX a A B j (by omega) P e;rw[←h1,←h2,h]
lemma fF {n:ℕ} (a:ℕ) (A:1<=a) (D:a+1 < n) (j:ℕ) (P:Tri (j+2)) {C B:Tri n} (h:aE [⟨j,P⟩] a A (by simpa using D) C=aE [⟨j,P⟩] a A (by simpa using D) B):C=B:=by
 dsimp only[aE] at h;have i:∀{u v:ℕ} (e:u=v) {X Y:Tri u},O e X=O e Y->X=Y:=by intro u v e X Y E;subst e;exact E
 exact ki a A _ j P (i _ h)
lemma kj {m0 m1 m2 m3:ℕ} (hm0:2<=m0) (hm1:2<=m1) (hm2:2<=m2) (hm3:2<=m3) (D G E C:ℕ) {B A:Tri (o m0 m1 m2 m3)} (h:eH hm0 hm1 hm2 hm3 D G E C B=eH hm0 hm1 hm2 hm3 D G E C A) :B=A:=by
 unfold eH co at h;have i:∀{u v:ℕ} (e:u=v) {X Y:Tri u},O e X=O e Y->X=Y:=by intro u v e X Y H;subst e;exact H
 have h0:=fF 1 aw (by unfold o;omega) D (c9 D) (i _ (i _ h));have h1:=fF (m0+2) (by omega) (by unfold o;omega) G (c9 G) (i _ h0);have h2:=fF (m0+m1+3) (by omega) (by unfold o;omega) E (c9 E) (i _ h1);exact fF (m0+m1+m2+4) (by omega) (by unfold o;omega) C (c9 C) (i _ h2)
lemma kk {m0 m1 m2 m3:ℕ} (hm0:1<=m0) (hm1:1<=m1) (hm2:1<=m2) (hm3:1<=m3) (i e A B:bl) (h0:aH i=m0-1) (h1:aH e=m1-1) (h2:aH A=m2-1) (h3:aH B=m3-1) :o (i.length+1+aa i) (e.length+1+aa e) (A.length+1+aa A) (B.length+1+aa B)=o m0 m1 m2 m3:=by
 have:=aP i;have:=aP e
 have:=aP A;have:=aP B
 unfold o;omega
noncomputable def kl {m0 m1 m2 m3:ℕ} (V:Tri (o m0 m1 m2 m3)) (hV:IsAllEar m0 m1 m2 m3 V) :Σ C0 C1 C2 C3:bl,Σ' h0:aH C0=m0-1,Σ' h1:aH C1=m1-1,Σ' h2:aH C2=m2-1,Σ' h3:aH C3=m3-1,{T:Tri (o (C0.length+1) (C1.length+1) (C2.length+1) (C3.length+1)) //
   dL (C0.length+1) (C1.length+1) (C2.length+1) (C3.length+1) T/\
   O (kk hV.hm0 hV.hm1 hV.hm2 hV.hm3 C0 C1 C2 C3 h0 h1 h2 h3)
    (co C0 C1 C2 C3 aw aw aw aw T)=V}:=by
 have hm0:=hV.hm0;have hm1:=hV.hm1;have hm2:=hV.hm2;have hm3:=hV.hm3;have he0:=hV.he0;have he1:=hV.he1;have he2:=hV.he2;have he3:=hV.he3;obtain⟨C0,hs0,b0,c0,g3⟩:=fA (m0-1) 1 aw (by unfold o;omega) V;have he:=aP C0;let e:=C0.length+1;have h8:e+aa C0=m0:=by omega
 let L:Tri (o e m1 m2 m3):=O (by unfold o;omega) b0;have hins0':O (by unfold o;omega) (aE C0 1 aw (by unfold o;omega) L)=V:=by dsimp only[L];rw[d8,ba];exact g3
 have G:∀a b:ℕ,(ha:a < o m0 m1 m2 m3)->(hb:b < o m0 m1 m2 m3)->(a<=1\/m0<=a)->(b<=1\/m0<=b)->(a < 1\/m0 < b)->(⟨a,ha⟩,⟨b,hb⟩)∈V.1->(⟨if a<=1 then a else a-aa C0,by unfold o at ha ⊢;split_ifs<;>omega⟩,⟨if b<=1 then b else b-aa C0,by unfold o at hb ⊢;split_ifs<;>omega⟩)∈L.1:=by
  intro a b ha hb h1 h2 a4 hmem;have hmem':(⟨a,by unfold o at ha ⊢;omega⟩,⟨b,by unfold o at hb ⊢;omega⟩)∈ (aE C0 1 aw (by unfold o;omega) L).1:=by rw[←hins0',aq] at hmem;exact hmem
  exact eG C0 1 aw (by unfold o;omega) L a b _ _ (by omega) (by omega) (by omega) hmem'
 have e1:(⟨1,by unfold o;omega⟩,⟨o e m1 m2 m3-1,by unfold o;omega⟩)∈L.1:=by have A:=G 1 (o m0 m1 m2 m3-1) _ _ (ab aw) (ac (by unfold o;omega)) (ac (by unfold o;omega)) he0;convert A using 1;exact al (ad (by simp)) (ad (by dsimp only;rw[aj (by unfold o;omega)];unfold o;omega))
 have c2:(⟨e,by unfold o;omega⟩,⟨e+2,by unfold o;omega⟩)∈L.1:=by have A:=G m0 (m0+2) _ _ (ac aw) (ac (by omega)) (ac (by omega)) he1;convert A using 1;exact al (ad (by dsimp only;split_ifs<;>omega)) (ad (by dsimp only;rw[aj (by omega)];omega))
 have e3:(⟨e+m1+1,by unfold o;omega⟩,⟨e+m1+3,by unfold o;omega⟩)∈L.1:=by have A:=G (m0+m1+1) (m0+m1+3) _ _ (ac (by omega)) (ac (by omega)) (ac (by omega)) he2;convert A using 1;exact al (ad (by dsimp only;rw[aj (by omega)];omega)) (ad (by dsimp only;rw[aj (by omega)];omega))
 have d1:(⟨e+m1+m2+2,by unfold o;omega⟩,⟨e+m1+m2+4,by unfold o;omega⟩)∈L.1:=by have A:=G (m0+m1+m2+2) (m0+m1+m2+4) _ _ (ac (by omega)) (ac (by omega)) (ac (by omega)) he3;convert A using 1;exact al (ad (by dsimp only;rw[aj (by omega)];omega)) (ad (by dsimp only;rw[aj (by omega)];omega))
 have b5:∀d∈L.1,¬(1<=d.1.val/\d.2.val<=e):=fun d C h=>
  c0 _ ((aq _ b0 d).mp C) ⟨h.1,by dsimp;omega⟩
 obtain⟨C1,hs1,a5,d0,g2⟩:=fA (m1-1) (e+2) (by omega) (by unfold o;omega) L;have hf:=aP C1;let i:=C1.length+1;have d4:i+aa C1=m1:=by omega
 let E:Tri (o e i m2 m3):=O (by unfold o;omega) a5;have hins1':O (by unfold o;omega) (aE C1 (e+2) (by omega) (by unfold o;omega) E)=L:=by dsimp only[E];rw[d8,ba];exact g2
 have H:∀a b:ℕ,(ha:a < o e m1 m2 m3)->(hb:b < o e m1 m2 m3)->(a<=e+2\/e+m1+1<=a)->(b<=e+2\/e+m1+1<=b)->(a < e+2\/e+m1+1 < b)->(⟨a,ha⟩,⟨b,hb⟩)∈L.1->(⟨if a<=e+2 then a else a-aa C1,by unfold o at ha ⊢;split_ifs<;>omega⟩,⟨if b<=e+2 then b else b-aa C1,by unfold o at hb ⊢;split_ifs<;>omega⟩)∈E.1:=by
  intro a b ha hb h1 h2 a4 hmem;have hmem':(⟨a,by unfold o at ha ⊢;omega⟩,⟨b,by unfold o at hb ⊢;omega⟩)∈ (aE C1 (e+2) (by omega) (by unfold o;omega) E).1:=by rw[←hins1',aq] at hmem;exact hmem
  exact eG C1 (e+2) (by omega) (by unfold o;omega) E a b _ _ (by omega) (by omega) (by omega) hmem'
 have f1:(⟨1,by unfold o;omega⟩,⟨o e i m2 m3-1,by unfold o;omega⟩)∈E.1:=by have A:=H 1 (o e m1 m2 m3-1) _ _ (ab (by omega)) (ac (by unfold o;omega)) (ab (by omega)) e1;convert A using 1;exact al (ad (by dsimp only;rw[ao (by omega)])) (ad (by dsimp only;rw[aj (by unfold o;omega)];unfold o;omega))
 have e5:(⟨e,by unfold o;omega⟩,⟨e+2,by unfold o;omega⟩)∈E.1:=by have A:=H e (e+2) _ _ (ab (by omega)) (ab aw) (ab (by omega)) c2;convert A using 1;exact al (ad (by dsimp only;rw[ao (by omega)])) (ad (by dsimp only;rw[ao aw]))
 have e6:(⟨e+i+1,by unfold o;omega⟩,⟨e+i+3,by unfold o;omega⟩)∈E.1:=by have A:=H (e+m1+1) (e+m1+3) _ _ (ac aw) (ac (by omega)) (ac (by omega)) e3;convert A using 1;exact al (ad (by dsimp only;split_ifs<;>omega)) (ad (by dsimp only;rw[aj (by omega)];omega))
 have d3:(⟨e+i+m2+2,by unfold o;omega⟩,⟨e+i+m2+4,by unfold o;omega⟩)∈E.1:=by have A:=H (e+m1+m2+2) (e+m1+m2+4) _ _ (ac (by omega)) (ac (by omega)) (ac (by omega)) d1;convert A using 1;exact al (ad (by dsimp only;rw[aj (by omega)];omega)) (ad (by dsimp only;rw[aj (by omega)];omega))
 have b7:∀d∈E.1,¬(1<=d.1.val/\d.2.val<=e):=fun d C ⟨hd1,Y⟩=>by
  have h12:=(E.2.1 d C).1;have A:=eY C1 (e+2) (by omega) (by unfold o;omega) E C (ab (by omega)) (ab (by omega));have hm1:(⟨d.1.val,by unfold o;omega⟩,⟨d.2.val,by unfold o;omega⟩)∈L.1:=by rw[←hins1',aq];convert A using 1;exact al (ad (by dsimp only;rw[ao (by omega)])) (ad (by dsimp only;rw[ao (by omega)]))
  exact b5 _ hm1 ⟨hd1,Y⟩
 have b4:∀d∈E.1,¬(e+2<=d.1.val/\d.2.val<=e+i+1):=fun d C h=>
  d0 _ ((aq _ a5 d).mp C) ⟨h.1,by dsimp;omega⟩
 obtain⟨C2,hs2,a7,e2,f2⟩:=fA (m2-1) (e+i+3) (by omega) (by unfold o;omega) E;have hg:=aP C2;let B:=C2.length+1;have Z:B+aa C2=m2:=by omega
 let D:Tri (o e i B m3):=O (by unfold o;omega) a7;have hins2':O (by unfold o;omega) (aE C2 (e+i+3) (by omega) (by unfold o;omega) D)=E:=by dsimp only[D];rw[d8,ba];exact f2
 have K:∀a b:ℕ,(ha:a < o e i m2 m3)->(hb:b < o e i m2 m3)->(a<=e+i+3\/e+i+m2+2<=a)->(b<=e+i+3\/e+i+m2+2<=b)->(a < e+i+3\/e+i+m2+2 < b)->(⟨a,ha⟩,⟨b,hb⟩)∈E.1->(⟨if a<=e+i+3 then a else a-aa C2,by unfold o at ha ⊢;split_ifs<;>omega⟩,⟨if b<=e+i+3 then b else b-aa C2,by unfold o at hb ⊢;split_ifs<;>omega⟩)∈D.1:=by
  intro a b ha hb h1 h2 a4 hmem;have hmem':(⟨a,by unfold o at ha ⊢;omega⟩,⟨b,by unfold o at hb ⊢;omega⟩)∈ (aE C2 (e+i+3) (by omega) (by unfold o;omega) D).1:=by rw[←hins2',aq] at hmem;exact hmem
  exact eG C2 (e+i+3) (by omega) (by unfold o;omega) D a b _ _ (by omega) (by omega) (by omega) hmem'
 have d5:(⟨1,by unfold o;omega⟩,⟨o e i B m3-1,by unfold o;omega⟩)∈D.1:=by have A:=K 1 (o e i m2 m3-1) _ _ (ab (by omega)) (ac (by unfold o;omega)) (ab (by omega)) f1;convert A using 1;exact al (ad (by dsimp only;rw[ao (by omega)])) (ad (by dsimp only;rw[aj (by unfold o;omega)];unfold o;omega))
 have e0:(⟨e,by unfold o;omega⟩,⟨e+2,by unfold o;omega⟩)∈D.1:=by have A:=K e (e+2) _ _ (ab (by omega)) (ab (by omega)) (ab (by omega)) e5;convert A using 1;exact al (ad (by dsimp only;rw[ao (by omega)])) (ad (by dsimp only;rw[ao (by omega)]))
 have d6:(⟨e+i+1,by unfold o;omega⟩,⟨e+i+3,by unfold o;omega⟩)∈D.1:=by have A:=K (e+i+1) (e+i+3) _ _ (ab (by omega)) (ab aw) (ab (by omega)) e6;convert A using 1;exact al (ad (by dsimp only;rw[ao (by omega)])) (ad (by dsimp only;rw[ao aw]))
 have e4:(⟨e+i+B+2,by unfold o;omega⟩,⟨e+i+B+4,by unfold o;omega⟩)∈D.1:=by have A:=K (e+i+m2+2) (e+i+m2+4) _ _ (ac aw) (ac (by omega)) (ac (by omega)) d3;convert A using 1;exact al (ad (by dsimp only;split_ifs<;>omega)) (ad (by dsimp only;rw[aj (by omega)];omega))
 have b6:∀d∈D.1,¬(1<=d.1.val/\d.2.val<=e):=fun d C ⟨hd1,Y⟩=>by
  have h12:=(D.2.1 d C).1;have A:=eY C2 (e+i+3) (by omega) (by unfold o;omega) D C (ab (by omega)) (ab (by omega));have hm2:(⟨d.1.val,by unfold o;omega⟩,⟨d.2.val,by unfold o;omega⟩)∈E.1:=by rw[←hins2',aq];convert A using 1;exact al (ad (by dsimp only;rw[ao (by omega)])) (ad (by dsimp only;rw[ao (by omega)]))
  exact b7 _ hm2 ⟨hd1,Y⟩
 have b3:∀d∈D.1,¬(e+2<=d.1.val/\d.2.val<=e+i+1):=fun d C ⟨hd1,Y⟩=>by
  have h12:=(D.2.1 d C).1;have A:=eY C2 (e+i+3) (by omega) (by unfold o;omega) D C (ab (by omega)) (ab (by omega));have hm2:(⟨d.1.val,by unfold o;omega⟩,⟨d.2.val,by unfold o;omega⟩)∈E.1:=by rw[←hins2',aq];convert A using 1;exact al (ad (by dsimp only;rw[ao (by omega)])) (ad (by dsimp only;rw[ao (by omega)]))
  exact b4 _ hm2 ⟨hd1,Y⟩
 have bs:∀d∈D.1,¬(e+i+3<=d.1.val/\d.2.val<=e+i+B+2):=fun d C h=>
  e2 _ ((aq _ a7 d).mp C) ⟨h.1,by dsimp;omega⟩
 obtain⟨C3,hs3,a6,d2,g1⟩:=fA (m3-1) (e+i+B+4) (by omega) (by unfold o;omega) D;have hc:=aP C3;let X:=C3.length+1;have U:X+aa C3=m3:=by omega
 let T:Tri (o e i B X):=O (by unfold o;omega) a6;have hins3':O (by unfold o;omega) (aE C3 (e+i+B+4) (by omega) (by unfold o;omega) T)=D:=by dsimp only[T];rw[d8,ba];exact g1
 have N:∀a b:ℕ,(ha:a < o e i B m3)->(hb:b < o e i B m3)->(a<=e+i+B+4\/e+i+B+m3+3<=a)->(b<=e+i+B+4\/e+i+B+m3+3<=b)->(a < e+i+B+4\/e+i+B+m3+3 < b)->(⟨a,ha⟩,⟨b,hb⟩)∈D.1->(⟨if a<=e+i+B+4 then a else a-aa C3,by unfold o at ha ⊢;split_ifs<;>omega⟩,⟨if b<=e+i+B+4 then b else b-aa C3,by unfold o at hb ⊢;split_ifs<;>omega⟩)∈T.1:=by
  intro a b ha hb h1 h2 a4 hmem;have hmem':(⟨a,by unfold o at ha ⊢;omega⟩,⟨b,by unfold o at hb ⊢;omega⟩)∈ (aE C3 (e+i+B+4) (by omega) (by unfold o;omega) T).1:=by rw[←hins3',aq] at hmem;exact hmem
  exact eG C3 (e+i+B+4) (by omega) (by unfold o;omega) T a b _ _ (by omega) (by omega) (by omega) hmem'
 have g0:(⟨1,by unfold o;omega⟩,⟨o e i B X-1,by unfold o;omega⟩)∈T.1:=by have A:=N 1 (o e i B m3-1) _ _ (ab (by omega)) (ac (by unfold o;omega)) (ab (by omega)) d5;convert A using 1;exact al (ad (by dsimp only;rw[ao (by omega)])) (ad (by dsimp only;unfold o;split_ifs<;>omega))
 have f3:(⟨e,by unfold o;omega⟩,⟨e+2,by unfold o;omega⟩)∈T.1:=by have A:=N e (e+2) _ _ (ab (by omega)) (ab (by omega)) (ab (by omega)) e0;convert A using 1;exact al (ad (by dsimp only;rw[ao (by omega)])) (ad (by dsimp only;rw[ao (by omega)]))
 have fc:(⟨e+i+1,by unfold o;omega⟩,⟨e+i+3,by unfold o;omega⟩)∈T.1:=by have A:=N (e+i+1) (e+i+3) _ _ (ab (by omega)) (ab (by omega)) (ab (by omega)) d6;convert A using 1;exact al (ad (by dsimp only;rw[ao (by omega)])) (ad (by dsimp only;rw[ao (by omega)]))
 have h4:(⟨e+i+B+2,by unfold o;omega⟩,⟨e+i+B+4,by unfold o;omega⟩)∈T.1:=by have A:=N (e+i+B+2) (e+i+B+4) _ _ (ab (by omega)) (ab aw) (ab (by omega)) e4;convert A using 1;exact al (ad (by dsimp only;rw[ao (by omega)])) (ad (by dsimp only;rw[ao aw]))
 have Q:∀d∈T.1,d.2.val<=e+i+B+2->(⟨d.1.val,by unfold o;omega⟩,⟨d.2.val,by unfold o;omega⟩)∈D.1:=by intro d C Y;have A:=eY C3 (e+i+B+4) (by omega) (by unfold o;omega) T C (ab (by have:=(T.2.1 d C).1;omega)) (ab (by omega));rw[←hins3',aq];convert A using 1;exact al (ad (by dsimp only;rw[ao (by have:=(T.2.1 d C).1;omega)])) (ad (by dsimp only;rw[ao (by omega)]))
 have bz:dL e i B X T:=by
  refine⟨⟨by omega,by omega,by omega,by omega,g0,f3,fc,h4⟩,?_⟩
  intro d C;refine⟨fun h=>b6 _ (Q d C (by omega)) h,fun h=>b3 _ (Q d C (by omega)) h,fun h=>bs _ (Q d C (by omega)) h,fun h=>d2 _ ((aq _ a6 d).mp C) ⟨h.1,by dsimp;omega⟩⟩
 refine⟨C0,C1,C2,C3,hs0,hs1,hs2,hs3,⟨T,bz,?_⟩⟩
 dsimp only[co];have h7:o e i B m3=o e i B (X+aa C3):=af (o e i B) U.symm;have h5:o e i m2 m3=o e i (B+aa C2) (X+aa C3):=by rw[Z,U]
 have h6:o e m1 m2 m3=o e (i+aa C1) (B+aa C2) (X+aa C3):=by rw[d4,Z,U]
 let X3:Tri (o e i B (X+aa C3)):=
  O (by unfold o;omega) (aE C3 (e+i+B+4) (by omega) (by unfold o;omega) T)
 let X2:Tri (o e i (B+aa C2) (X+aa C3)):=
  O (by unfold o;omega) (aE C2 (e+i+3) (by omega) (by unfold o;omega) X3)
 let X1:Tri (o e (i+aa C1) (B+aa C2) (X+aa C3)):=
  O (by unfold o;omega) (aE C1 (e+2) (by omega) (by unfold o;omega) X2)
 have c3:X3=O h7 D:=by dsimp only[X3];rw[←hins3',ba]
 have cs:X2=O h5 E:=by dsimp only[X2];rw[c3,d8 C2 h7,ba,←hins2',ba]
 have c1:X1=O h6 L:=by dsimp only[X1];rw[cs,d8 C1 h5,ba,←hins1',ba]
 change O _ (O _ (aE C0 1 aw (by unfold o;omega) X1))=V;rw[c1,d8 C0 h6,ba,ba];exact hins0'
def fG (r0 r1 r2 r3:ℕ) (T:Tri (o r0 r1 r2 r3)):Prop:=∃d∈T.1,(1<=d.1.val/\d.1.val<=r0)/\(r0+r1+3<=d.2.val/\d.2.val<=r0+r1+r2+2)
def gm (r0 r1 r2 r3:ℕ) (T:Tri (o r0 r1 r2 r3)):Prop:=∃d∈T.1,(r0+2<=d.1.val/\d.1.val<=r0+r1+1)/\(r0+r1+r2+4<=d.2.val/\d.2.val<=r0+r1+r2+r3+3)
lemma km {B C E L:ℕ} {T:Tri (o B C E L)} (Y:dL B C E L T):fG B C E L T\/gm B C E L T:=by
 let i:ℕ->ℕ:=fun v=>
  if v<=B then 0 else if v<=B+C+1 then 1 else if v<=B+C+E+2 then 2 else 3
 let f:Fin (o B C E L)->Fin 4:=fun v=>⟨i v.val,by dsimp[i];split_ifs<;>omega⟩
 have H:cu f:=by intro a b V;simp only[f,i,bb] at V ⊢;split_ifs<;>omega
 have G:cz f:=by
  intro y;fin_cases y
  . exact⟨⟨0,by unfold o;omega⟩,ad (by simp[f,i])⟩
  . exact⟨⟨B+1,by unfold o;omega⟩,ad (by dsimp[f,i];split_ifs<;>omega)⟩
  . exact⟨⟨B+C+2,by unfold o;omega⟩,ad (by dsimp[f,i];split_ifs<;>omega)⟩
  . exact⟨⟨B+C+E+3,by unfold o;omega⟩,ad (by dsimp[f,i];split_ifs<;>omega)⟩
 let Q:Tri 4:=push f H G T;have X:Q.1.card=1:=cV (by omega) Q;obtain⟨e,he⟩:=card_pos.mp (by omega:0 < Q.1.card);have A:=Q.2.1 e he;have D:e∈bO f T.1:=he;simp only[bO,bD,bc] at D;obtain⟨⟨d,K,N⟩,_⟩:=D;have a4:=gl Y.1 K;have h12:i d.1.val+2<=i d.2.val:=by rw[←N] at A;exact A.1
 have a5:¬(i d.1.val=0/\i d.2.val+1=4):=by rw[←N] at A;exact A.2
 have Z:i d.2.val < 4:=(f d.2).isLt;have U:(i d.1.val=0/\i d.2.val=2)\/(i d.1.val=1/\i d.2.val=3):=by omega
 rcases U with ⟨h1,h2⟩|⟨h1,h2⟩
 . left;refine⟨d,K,?_,?_⟩
   . dsimp only[i] at h1;split_ifs at h1<;>omega
   . dsimp only[i] at h2;split_ifs at h2<;>omega
 . right;refine⟨d,K,?_,?_⟩
   . dsimp only[i] at h1;split_ifs at h1<;>omega
   . dsimp only[i] at h2;have:=d.2.isLt;unfold o at this;split_ifs at h2<;>omega
lemma kn {C A B D:ℕ} {T:Tri (o C A B D)} (Z:dL C A B D T) (h13:gm C A B D T) :
 let T':Tri (o D B A C):=O (by unfold o;omega) (bn T)
 dL D B A C T'/\fG D B A C T':=by
 intro T';obtain⟨⟨hm0,hm1,hm2,hm3,he0,he1,he2,he3⟩,X⟩:=Z;have i:∀a b:ℕ,(ha:0 < a)->(Q:a < b)->(hb:b < o C A B D)->(⟨a,by omega⟩,⟨b,hb⟩)∈T.1->(⟨o C A B D-b,by unfold o at hb ⊢;omega⟩,⟨o C A B D-a,by unfold o at hb ⊢;omega⟩)∈T'.1:=by
  intro a b ha Q hb E;have hi:bH (⟨a,by omega⟩,⟨b,hb⟩)∈(bn T).1:=aL ⟨_,E,rfl⟩
  obtain⟨A,B⟩:=d7 (d:=(⟨a,by omega⟩,⟨b,hb⟩)) ha Q
  rw[aq];convert hi using 1;exact al (ad A.symm) (ad B.symm)
 have N:(⟨1,by unfold o;omega⟩,⟨o D B A C-1,by unfold o;omega⟩)∈T'.1:=by have E:=i 1 (o C A B D-1) (by omega) (by unfold o;omega) (by unfold o;omega) he0;convert E using 1;exact al (ad (by dsimp only;unfold o;omega)) (ad (by dsimp only;unfold o;omega))
 have K:(⟨D,by unfold o;omega⟩,⟨D+2,by unfold o;omega⟩)∈T'.1:=by have E:=i (C+A+B+2) (C+A+B+4) (by omega) (by omega) (by unfold o;omega) he3;convert E using 1;exact al (ad (by dsimp only;unfold o;omega)) (ad (by dsimp only;unfold o;omega))
 have G:(⟨D+B+1,by unfold o;omega⟩,⟨D+B+3,by unfold o;omega⟩)∈T'.1:=by have E:=i (C+A+1) (C+A+3) (by omega) (by omega) (by unfold o;omega) he2;convert E using 1;exact al (ad (by dsimp only;unfold o;omega)) (ad (by dsimp only;unfold o;omega))
 have L:(⟨D+B+A+2,by unfold o;omega⟩,⟨D+B+A+4,by unfold o;omega⟩)∈T'.1:=by have E:=i C (C+2) (by omega) (by omega) (by unfold o;omega) he1;convert E using 1;exact al (ad (by dsimp only;unfold o;omega)) (ad (by dsimp only;unfold o;omega))
 refine⟨⟨⟨hm3,hm2,hm1,hm0,N,K,G,L⟩,?_⟩,?_⟩
 . intro d hd;have hd':=(aq _ (bn T) d).mp hd;obtain⟨e,H,U⟩:=an hd';have a7:=gl ⟨hm0,hm1,hm2,hm3,he0,he1,he2,he3⟩ H;have a5:=(T.2.1 e H).1;obtain⟨b4,b6⟩:=d7 (d:=e) (by omega) (by omega);have h1:d.1.val=o C A B D-e.2.val:=(by have:=aB U;dsimp only at this;omega);have h2:d.2.val=o C A B D-e.1.val:=(by have:=aC U;dsimp only at this;omega);have a4:=X e H;have V:=e.2.isLt;unfold o at h1 h2 V;exact⟨by omega,by omega,by omega,by omega⟩
 . obtain⟨d,Y,⟨b5,b3⟩,⟨b0,a6⟩⟩:=h13;have E:=i d.1.val d.2.val (by omega) (by omega) d.2.isLt Y;exact⟨_,E,⟨by dsimp only;unfold o;omega,by dsimp only;unfold o;omega⟩,⟨by dsimp only;unfold o;omega,by dsimp only;unfold o;omega⟩⟩
def I (w:List Bool):ℕ:=w.count false
def F (w:List Bool):ℕ:=w.count true
@[simp] lemma dM:I []=0:=rfl
@[simp] lemma dF:F []=0:=rfl
@[simp] lemma cb (w:List Bool):I (false::w)=I w+1:=by simp[I]
@[simp] lemma cf (w:List Bool):I (true::w)=I w:=by simp[I]
@[simp] lemma bW (w:List Bool):F (false::w)=F w:=by simp[F]
@[simp] lemma bP (w:List Bool):F (true::w)=F w+1:=by simp[F]
lemma bS (w:List Bool):I w+F w=w.length:=by
 induction w with
 | nil=>rfl
 | cons b w e=>cases b<;>(simp;omega)
lemma aX (u v:List Bool):I (u++v)=I u+I v:=by simp[I,List.count_append]
lemma aT (u v:List Bool):F (u++v)=F u+F v:=by simp[F,List.count_append]
def ap (x y:ℕ):List Bool->bf (ℕ×ℕ)
 | []=>{(x,y)}
 | false::w=>insert (x,y) (ap (x+1) y w)
 | true::w=>insert (x,y) (ap x (y-1) w)
lemma cG (x y:ℕ) (w:List Bool):(x,y)∈ap x y w:=by
 cases w with
 | nil=>simp[ap]
 | cons b w=>cases b<;>simp[ap]
lemma gn (x y:ℕ) (w:List Bool) (e:F w<=y) :(x+I w,y-F w)∈ap x y w:=by
 induction w generalizing x y with
 | nil=>simp[ap]
 | cons b w i=>
  cases b
  . simp only[cb,bW,ap] at e ⊢;exact ca (by convert i (x+1) y e using 1;(ext<;>dsimp;omega))
  . simp only[cf,bP,ap] at e ⊢;exact ca (by convert i x (y-1) (by omega) using 1;(ext<;>dsimp;omega))
lemma aD {x y:ℕ} {w:List Bool} (i:F w<=y) {p:ℕ×ℕ} (e:p∈ap x y w) :x<=p.1/\p.1<=x+I w/\y-F w<=p.2/\p.2<=y:=by
 induction w generalizing x y with
 | nil=>simp[ap] at e;subst e;simp
 | cons b w A=>
  cases b
  . simp only[ap,aQ,cb,bW] at i e ⊢;rcases e with rfl|hp'
    . omega
    . have h:=A i hp';omega
  . simp only[ap,aQ,cf,bP] at i e ⊢;rcases e with rfl|hp'
    . omega
    . have h:=A (by omega) hp';omega
lemma dN (x y:ℕ) (w:List Bool) (i:F w<=y) :(ap x y w).card=w.length+1:=by
 induction w generalizing x y with
 | nil=>simp[ap]
 | cons b w A=>
  cases b
  . simp only[ap,bW,bY] at i ⊢;have e:(x,y)∉ap (x+1) y w:=fun h=>by
     have:=aD i h;omega
    rw[card_insert_of_notMem e,A (x+1) y i]
  . simp only[ap,bP,bY] at i ⊢;have e:(x,y)∉ap x (y-1) w:=fun h=>by
     have:=aD (by omega) h;omega
    rw[card_insert_of_notMem e,A x (y-1) (by omega)]
lemma em (x y:ℕ) (w:List Bool) (A:F w<=y) :∀p∈ap x y w,∀q∈ap x y w,(p.1<=q.1/\q.2<=p.2)\/(q.1<=p.1/\p.2<=q.2):=by
 induction w generalizing x y with
 | nil=>intro p i q e;simp[ap] at i e;subst i;subst e;left;exact⟨aw,aw⟩
 | cons b w B=>
  cases b
  . intro p i q e;simp only[ap,aQ,bW] at A i e;rcases i with rfl|hp'<;>rcases e with rfl|hq'
    . left;exact⟨aw,aw⟩
    . have:=aD A hq';left;omega
    . have:=aD A hp';right;omega
    . exact B (x+1) y A p hp' q hq'
  . intro p i q e;simp only[ap,aQ,bP] at A i e;rcases i with rfl|hp'<;>rcases e with rfl|hq'
    . left;exact⟨aw,aw⟩
    . have:=aD (by omega) hq';left;omega
    . have:=aD (by omega) hp';right;omega
    . exact B x (y-1) (by omega) p hp' q hq'
lemma eZ (x y:ℕ) (D e:List Bool) (h1:F D<=y) (h2:F e<=y) (B:ap x y D=ap x y e):D=e:=by
 induction D generalizing x y e with
 | nil=>
  have H:=af card B;rw[dN x y [] h1,dN x y e h2] at H;cases e with
  | nil=>rfl
  | cons _ _=>simp at H
 | cons b₁ A K=>
  cases e with
  | nil=>have H:=af card B;rw[dN x y (b₁::A) h1,dN x y [] h2] at H;simp at H
  | cons b₂ i=>
   cases b₁<;>cases b₂
   . have E:(x,y)∉ap (x+1) y A:=fun h=>by
      have:=aD (by simpa using h1) h;omega
     have C:(x,y)∉ap (x+1) y i:=fun h=>by
      have:=aD (by simpa using h2) h;omega
     have heq':=af (fun S=>S.erase (x,y)) B;simp only[ap,erase_insert E,erase_insert C] at heq';exact af (List.cons false) (K (x+1) y i (by simpa using h1) (by simpa using h2) heq')
   . exfalso;have G:(x+1,y)∈ap x y (false::A):=ca (cG (x+1) y A);rw[B] at G;simp only[ap,aQ] at G;rcases G with h|h
     . have:=af Prod.fst h;omega
     . have:=aD (by simp at h2;omega) h;simp at h2;omega
   . exfalso;have G:(x+1,y)∈ap x y (false::i):=ca (cG (x+1) y i);rw[←B] at G;simp only[ap,aQ] at G;rcases G with h|h
     . have:=af Prod.fst h;omega
     . have:=aD (by simp at h1;omega) h;simp at h1;omega
   . have E:(x,y)∉ap x (y-1) A:=fun h=>by
      have:=aD (by simp at h1;omega) h;simp at h1;omega
     have C:(x,y)∉ap x (y-1) i:=fun h=>by
      have:=aD (by simp at h2;omega) h;simp at h2;omega
     have heq':=af (fun S=>S.erase (x,y)) B;simp only[ap,erase_insert E,erase_insert C] at heq';exact af (List.cons true) (K x (y-1) i (by simp at h1;omega) (by simp at h2;omega) heq')
lemma e7 {S:bf (ℕ×ℕ)} {x0 x1 y0 y1:ℕ} (G:x0<=x1) (E:y0<=y1) (hb:∀p∈S,x0<=p.1/\p.1<=x1/\y0<=p.2/\p.2<=y1) (A:∀p∈S,∀q∈S,(p.1<=q.1/\q.2<=p.2)\/(q.1<=p.1/\p.2<=q.2)) :S.card<=(x1-x0)+(y1-y0)+1:=by
 let e:ℕ×ℕ->ℕ:=fun p=>(p.1-x0)+(y1-p.2);have B:=card_le_card_of_injOn (t:=range ((x1-x0)+(y1-y0)+1)) e (fun p i=>bq.mpr (by have:=hb p i;dsimp[e];omega)) (fun p i q C D=>by
   have hp':=hb p i;have hq':=hb q C;rcases A p i q C with ⟨h1,h2⟩|⟨h1,h2⟩<;>
    (dsimp[e] at D;exact al (by omega) (by omega)))
 simpa using B
lemma e8:∀(L:ℕ) {S:bf (ℕ×ℕ)} {x0 x1 y0 y1:ℕ},x0<=x1->y0<=y1->(x1-x0)+(y1-y0)=L->(∀p∈S,x0<=p.1/\p.1<=x1/\y0<=p.2/\p.2<=y1)->(∀p∈S,∀q∈S,(p.1<=q.1/\q.2<=p.2)\/(q.1<=p.1/\p.2<=q.2))->S.card=L+1->∃w:List Bool,I w=x1-x0/\F w=y1-y0/\S=ap x0 y1 w:=by
 intro L;induction L with
 | zero=>
  intro S x0 x1 y0 y1 hx hy hL hb _ D;have b3:S⊆{(x0,y1)}:=fun p B=>by
   have:=hb p B;exact bo.mpr (al (by omega) (by omega))
  have Z:S={(x0,y1)}:=eq_of_subset_of_card_le b3 (by simp[D]);exact⟨[],by simp[I];omega,by simp[F];omega,Z⟩
 | succ L ih=>
  intro S x0 x1 y0 y1 hx hy hL hb E D;let e:ℕ×ℕ->ℕ:=fun p=>(p.1-x0)+(y1-p.2);have U:S.image e=range (L+2):=by
   apply eq_of_subset_of_card_le
   . intro r hr;obtain⟨p,B,rfl⟩:=an hr;have:=hb p B;exact bq.mpr (by dsimp[e];omega)
   . rw[card_range,card_image_of_injOn]
     . omega
     . intro p B q i Z;have hp':=hb p B;have hq':=hb q i;rcases E p B q i with ⟨h1,h2⟩|⟨h1,h2⟩<;>
        (dsimp[e] at Z;exact al (by omega) (by omega))
  have a5:0∈S.image e:=by rw[U];exact bq.mpr (by omega)
  have a7:1∈S.image e:=by rw[U];exact bq.mpr (by omega)
  obtain⟨p0,b0,b5⟩:=an a5;obtain⟨N,a4,b6⟩:=an a7;have T:p0=(x0,y1):=by have:=hb p0 b0;dsimp[e] at b5;exact al (by omega) (by omega)
  have A:(x0,y1)∈S:=T▸b0;have bz:=hb N a4;dsimp[e] at b6;let S':=S.erase (x0,y1);have C:S'.card=L+1:=by rw[card_erase_of_mem A,D];omega
  by_cases a6:N.1=x0+1
  . have X:N=(x0+1,y1):=al a6 (by omega);have K:∀q∈S',x0+1<=q.1/\q.1<=x1/\y0<=q.2/\q.2<=y1:=by
     intro q i;have G:=dp i;have H:=(cr.mp i).1;have b7:=hb q G;rcases E N a4 q G with ⟨h1,h2⟩|⟨h1,h2⟩
     . omega
     . by_cases b4:q.1=x0
       . exfalso;exact H (al b4 (by omega))
       . omega
    obtain⟨w',V,Q,Y⟩:=ih (S:=S') (x0:=x0+1) (x1:=x1) (y0:=y0) (y1:=y1) (by omega) hy (by omega) K (fun p B q i=>E p (dp B) q (dp i)) C;refine⟨false::w',by simp[V];omega,by simp[Q],?_⟩
    rw[ap,←Y,insert_erase A]
  . have X:N=(x0,y1-1):=al (by omega) (by omega);have K:∀q∈S',x0<=q.1/\q.1<=x1/\y0<=q.2/\q.2<=y1-1:=by
     intro q i;have G:=dp i;have H:=(cr.mp i).1;have b7:=hb q G;rcases E N a4 q G with ⟨h1,h2⟩|⟨h1,h2⟩
     . omega
     . by_cases bs:q.2=y1
       . exfalso;exact H (al (by omega) bs)
       . omega
    obtain⟨w',V,Q,Y⟩:=ih (S:=S') (x0:=x0) (x1:=x1) (y0:=y0) (y1:=y1-1) hx (by omega) (by omega) K (fun p B q i=>E p (dp B) q (dp i)) C;refine⟨true::w',by simp[V],by simp[Q];omega,?_⟩
    rw[ap,←Y,insert_erase A]
def ae (W03 W01 W02:List Bool):ℕ:=1+I W03+I W02+I W01
def ag (W12 W01:List Bool):ℕ:=1+F W01+I W12
def ah (W12 W23 W02:List Bool):ℕ:=1+F W12+F W02+I W23
def ai (W03 W23:List Bool):ℕ:=1+F W23+F W03
def bI (W03 W12 W01 W23 W02:List Bool):bf (ℕ×ℕ):=
 let r0:=ae W03 W01 W02
 let r1:=ag W12 W01
 let r2:=ah W12 W23 W02
 let r3:=ai W03 W23
 let xL:=1+I W03
 let xR:=xL+I W02
 let yS:=r0+2+F W01
 let zL:=r0+r1+3+F W12
 let zR:=zL+F W02
 let wS:=r0+r1+r2+4+F W23
 ap 1 (o r0 r1 r2 r3-1) W03∪
 ap xL zR W02∪
 ap xR yS W01∪
 ap yS zL W12∪
 ap zR wS W23
lemma es (G D H E B:List Bool) :
 let L:=ae G H B
 let V:=ag D H
 let r2:=ah D E B
 let r3:=ai G E
 let n:=o L V r2 r3
 (∀p∈bI G D H E B,p.1 < n/\p.2 < n/\p.1+2<=p.2/\¬(p.1=0/\p.2+1=n))/\
 (∀p∈bI G D H E B,∀q∈bI G D H E B,¬((p.1 < q.1/\q.1 < p.2/\p.2 < q.2)\/(q.1 < p.1/\p.1 < q.2/\q.2 < p.2)))/\
 (bI G D H E B).card=n-3:=by
 intro L V r2 r3 n;let xL:=1+I G;let xR:=xL+I B;let Z:=L+2+F H;let zL:=L+V+3+F D;let Y:=zL+F B;let wS:=L+V+r2+4+F E;let T:=ap 1 (n-1) G;let Q:=ap xL Y B;let U:=ap xR Z H;let X:=ap Z zL D;let a4:=ap Y wS E;have bs:L=1+I G+I B+I H:=rfl;have bz:V=1+F H+I D:=rfl;have c0:r2=1+F D+F B+I E:=rfl;have b7:r3=1+F E+F G:=rfl;have hn:n=L+V+r2+r3+4:=rfl;have i:∀p∈T,1<=p.1/\p.1<=xL/\wS<=p.2/\p.2<=n-1:=fun p N=>by
  have:=aD (by omega) N;omega
 have e:∀p∈Q,xL<=p.1/\p.1<=xR/\zL<=p.2/\p.2<=Y:=fun p N=>by
  have:=aD (by omega) N;omega
 have A:∀p∈U,xR<=p.1/\p.1<=L/\L+2<=p.2/\p.2<=Z:=fun p N=>by
  have:=aD (by omega) N;omega
 have C:∀p∈X,Z<=p.1/\p.1<=L+V+1/\L+V+3<=p.2/\p.2<=zL:=fun p N=>by
  have:=aD (by omega) N;omega
 have K:∀p∈a4,Y<=p.1/\p.1<=L+V+r2+2/\L+V+r2+4<=p.2/\p.2<=wS:=fun p N=>by
  have:=aD (by omega) N;omega
 have hmem:∀p,p∈bI G D H E B↔ p∈T\/p∈Q\/p∈U\/p∈X\/p∈a4:=fun p=>by
  simp only[bI,T,Q,U,X,a4,L,V,r2,r3,n,xL,xR,Z,zL,Y,wS,bi];tauto
 refine⟨?_,?_,?_⟩
 . intro p N;rcases (hmem p).mp N with h|h|h|h|h
   . have:=i p h;omega
   . have:=e p h;omega
   . have:=A p h;omega
   . have:=C p h;omega
   . have:=K p h;omega
 . intro p N q hq;have a7:=em 1 (n-1) G (by omega);have b0:=em xL Y B (by omega);have b3:=em xR Z H (by omega);have a6:=em Z zL D (by omega);have b4:=em Y wS E (by omega);rcases (hmem p).mp N with hp'|hp'|hp'|hp'|hp'<;>
   rcases (hmem q).mp hq with hq'|hq'|hq'|hq'|hq'
   . rcases a7 p hp' q hq' with ⟨a,b⟩|⟨a,b⟩<;>omega
   . have:=i p hp';have:=e q hq';omega
   . have:=i p hp';have:=A q hq';omega
   . have:=i p hp';have:=C q hq';omega
   . have:=i p hp';have:=K q hq';omega
   . have:=e p hp';have:=i q hq';omega
   . rcases b0 p hp' q hq' with ⟨a,b⟩|⟨a,b⟩<;>omega
   . have:=e p hp';have:=A q hq';omega
   . have:=e p hp';have:=C q hq';omega
   . have:=e p hp';have:=K q hq';omega
   . have:=A p hp';have:=i q hq';omega
   . have:=A p hp';have:=e q hq';omega
   . rcases b3 p hp' q hq' with ⟨a,b⟩|⟨a,b⟩<;>omega
   . have:=A p hp';have:=C q hq';omega
   . have:=A p hp';have:=K q hq';omega
   . have:=C p hp';have:=i q hq';omega
   . have:=C p hp';have:=e q hq';omega
   . have:=C p hp';have:=A q hq';omega
   . rcases a6 p hp' q hq' with ⟨a,b⟩|⟨a,b⟩<;>omega
   . have:=C p hp';have:=K q hq';omega
   . have:=K p hp';have:=i q hq';omega
   . have:=K p hp';have:=e q hq';omega
   . have:=K p hp';have:=A q hq';omega
   . have:=K p hp';have:=C q hq';omega
   . rcases b4 p hp' q hq' with ⟨a,b⟩|⟨a,b⟩<;>omega
 . have a5:Disjoint T Q:=dg.mpr fun p h1 h2=>by have:=i p h1;have:=e p h2;omega
   have hd1:Disjoint (T∪Q) U:=dg.mpr fun p h1 h2=>by
    rcases cg h1 with h|h<;>[have:=i p h;have:=e p h]<;>(have:=A p h2;omega)
   have b5:Disjoint (T∪Q∪U) X:=dg.mpr fun p h1 h2=>by
    simp only[bi] at h1;rcases h1 with (h|h)|h<;>[have:=i p h;have:=e p h;have:=A p h]<;>(have:=C p h2;omega)
   have b6:Disjoint (T∪Q∪U∪X) a4:=dg.mpr fun p h1 h2=>by
    simp only[bi] at h1;rcases h1 with ((h|h)|h)|h<;>
     [have:=i p h;have:=e p h;have:=A p h;have:=C p h]<;>(have:=K p h2;omega)
   change (T∪Q∪U∪X∪a4).card=n-3;rw[card_union_of_disjoint b6,card_union_of_disjoint b5,card_union_of_disjoint hd1,card_union_of_disjoint a5,dN 1 (n-1) G (by omega),dN xL Y B (by omega),dN xR Z H (by omega),dN Z zL D (by omega),dN Y wS E (by omega)]
   have:=bS G;have:=bS B;have:=bS H
   have:=bS D;have:=bS E
   omega
def bg (W03 W12 W01 W23 W02:List Bool) :Tri (o (ae W03 W01 W02) (ag W12 W01) (ah W12 W23 W02) (ai W03 W23)):=
 let n:=o (ae W03 W01 W02) (ag W12 W01) (ah W12 W23 W02) (ai W03 W23)
 let mkP:{x // x∈bI W03 W12 W01 W23 W02}->aK n:=fun p=>
  (⟨p.1.1,((es W03 W12 W01 W23 W02).1 p.1 p.2).1⟩,⟨p.1.2,((es W03 W12 W01 W23 W02).1 p.1 p.2).2.1⟩)
 dd (by unfold o;omega) ((bI W03 W12 W01 W23 W02).attach.image mkP) (fun d hd=>by
   obtain⟨p,_,rfl⟩:=an hd
   have hp:=(es W03 W12 W01 W23 W02).1 p.1 p.2
   exact⟨hp.2.2.1,hp.2.2.2⟩)
  (fun d₁ h₁ d₂ h₂=>by
   obtain⟨p,_,rfl⟩:=an h₁
   obtain⟨q,_,rfl⟩:=an h₂
   exact (es W03 W12 W01 W23 W02).2.1 p.1 p.2 q.1 q.2)
  (by
      rw[cM]
      . rw[card_attach];exact (es W03 W12 W01 W23 W02).2.2
      . intro a b hab
        apply cN
        exact al (aB hab) (aC hab))
lemma cp (C e B i A:List Bool) (d:Fin (o (ae C B A) (ag e B) (ah e i A) (ai C i))× Fin (o (ae C B A) (ag e B) (ah e i A) (ai C i))) :d∈(bg C e B i A).1↔(d.1.val,d.2.val)∈bI C e B i A:=by
 simp only[bg,dd,bc,mem_attach,true_and,Subtype.exists];constructor
 . rintro⟨p,D,rfl⟩;exact D
 . intro D;exact⟨(d.1.val,d.2.val),D,al (ad rfl) (ad rfl)⟩
lemma ia (B A e C i:List Bool) :dL (ae B e i) (ag A e) (ah A C i) (ai B C) (bg B A e C i):=by
 let H:=ae B e i;let K:=ag A e;let E:=ah A C i;let G:=ai B C;refine⟨⟨by unfold ae;omega,by unfold ag;omega,by unfold ah;omega,by unfold ai;omega,?_,?_,?_,?_⟩,?_⟩
 . rw[cp];unfold bI;exact bJ _ (bJ _ (bJ _ (bJ _ (cG 1 (o H K E G-1) B))))
 . rw[cp];unfold bI;refine bJ _ (bJ _ (bR _ ?_));convert gn (1+I B+I i) (ae B e i+2+F e) e (by omega) using 1;exact al rfl (by dsimp;omega)
 . rw[cp];unfold bI;refine bJ _ (bR _ ?_);convert gn (ae B e i+2+F e) (ae B e i+ag A e+3+F A) A (by omega) using 1;exact al (by dsimp only[ag];omega) (by dsimp;omega)
 . rw[cp];unfold bI;refine bR _ ?_;convert gn (ae B e i+ag A e+3+F A+F i) (ae B e i+ag A e+ah A C i+4+F C) C (by omega) using 1;exact al (by dsimp only[ah];omega) (by dsimp;omega)
 . intro d D;rw[cp] at D;simp only[bI,bi] at D;have h0:H=1+I B+I i+I e:=rfl;have h1:K=1+F e+I A:=rfl;have h2:E=1+F A+F i+I C:=rfl;have h3:G=1+F C+F B:=rfl;rcases D with (((h|h)|h)|h)|h
   . have:=aD (by unfold o;omega) h;unfold o at this;omega
   . have:=aD (by omega) h;omega
   . have:=aD (by omega) h;omega
   . have:=aD (by omega) h;omega
   . have:=aD (by omega) h;omega
lemma ko {D C E K A G e i B W02':List Bool} (U:ae D E A=ae G i W02') (Z:ag C E=ag e i) (b3:ah C K A=ah e B W02') (a6:ai D K=ai G B) (c3:O (by rw[U,Z,b3,a6]) (bg D C E K A)=bg G e i B W02') :D=G/\C=e/\E=i/\K=B/\A=W02':=by
 let H:=ae D E A;let N:=ag C E;let r2:=ah C K A;let r3:=ai D K;have L:bI D C E K A=bI G e i B W02':=by
  ext p;constructor<;>intro hp
  . have a7:=(es D C E K A).1 p hp;have hm:(⟨p.1,a7.1⟩,⟨p.2,a7.2.1⟩)∈(bg D C E K A).1:=(cp _ _ _ _ _ _).mpr hp;have hm':(⟨p.1,by rw[←U,←Z,←b3,←a6];exact a7.1⟩,⟨p.2,by rw[←U,←Z,←b3,←a6];exact a7.2.1⟩)∈ (bg G e i B W02').1:=by rw[←c3,aq];exact hm
    exact (cp _ _ _ _ _ _).mp hm'
  . have a7:=(es G e i B W02').1 p hp;have hm':(⟨p.1,a7.1⟩,⟨p.2,a7.2.1⟩)∈(bg G e i B W02').1:=(cp _ _ _ _ _ _).mpr hp;rw[←c3,aq] at hm';exact (cp _ _ _ _ _ _).mp hm'
 let f:ℕ×ℕ->ℕ:=fun p=>
  if p.1<=H then (if p.2<=H+N+1 then 2 else if p.2<=H+N+r2+2 then 1 else 0)
  else if p.1<=H+N+1 then 3 else 4
 have bs:∀(Y V a4 a5 X:List Bool),ae Y a4 X=H->ag V a4=N->ah V a5 X=r2->ai Y a5=r3->
  let b0:=ae Y a4 X;let b6:=ag V a4;let c2:=ah V a5 X;let d6:=ai Y a5;(∀p∈ap 1 (o b0 b6 c2 d6-1) Y,f p=0)/\
  (∀p∈ap (1+I Y) (b0+b6+3+F V+F X) X,f p=1)/\
  (∀p∈ap (1+I Y+I X) (b0+2+F a4) a4,f p=2)/\
  (∀p∈ap (b0+2+F a4) (b0+b6+3+F V) V,f p=3)/\
  (∀p∈ap (b0+b6+3+F V+F X) (b0+b6+c2+4+F a5) a5,f p=4):=by
  intro Y V a4 a5 X h0 h1 h2 h3;dsimp only[ae,ag,ah,ai,o] at h0 h1 h2 h3 ⊢;refine⟨?_,?_,?_,?_,?_⟩<;>(intro p hp;have:=aD (by omega) hp;dsimp only[f];split_ifs<;>omega)
 have hf:∀{X0 X1 X2 X3 X4:bf (ℕ×ℕ)},(∀p∈X0,f p=0)->(∀p∈X1,f p=1)->(∀p∈X2,f p=2)->(∀p∈X3,f p=3)->(∀p∈X4,f p=4)->(X0∪X1∪X2∪X3∪X4).filter (f ·=0)=X0/\(X0∪X1∪X2∪X3∪X4).filter (f ·=1)=X1/\(X0∪X1∪X2∪X3∪X4).filter (f ·=2)=X2/\(X0∪X1∪X2∪X3∪X4).filter (f ·=3)=X3/\(X0∪X1∪X2∪X3∪X4).filter (f ·=4)=X4:=by
  intro X0 X1 X2 X3 X4 h0 h1 h2 h3 h4;refine⟨?_,?_,?_,?_,?_⟩<;>(ext p;simp only[bD,bi];constructor)
  . rintro⟨(((h|h)|h)|h)|h,hp⟩
    . exact h
    . have:=h1 p h;omega
    . have:=h2 p h;omega
    . have:=h3 p h;omega
    . have:=h4 p h;omega
  . exact fun h=>⟨ab (ab (ab (ab h))),h0 p h⟩
  . rintro⟨(((h|h)|h)|h)|h,hp⟩
    . have:=h0 p h;omega
    . exact h
    . have:=h2 p h;omega
    . have:=h3 p h;omega
    . have:=h4 p h;omega
  . exact fun h=>⟨ab (ab (ab (ac h))),h1 p h⟩
  . rintro⟨(((h|h)|h)|h)|h,hp⟩
    . have:=h0 p h;omega
    . have:=h1 p h;omega
    . exact h
    . have:=h3 p h;omega
    . have:=h4 p h;omega
  . exact fun h=>⟨ab (ab (ac h)),h2 p h⟩
  . rintro⟨(((h|h)|h)|h)|h,hp⟩
    . have:=h0 p h;omega
    . have:=h1 p h;omega
    . have:=h2 p h;omega
    . exact h
    . have:=h4 p h;omega
  . exact fun h=>⟨ab (ac h),h3 p h⟩
  . rintro⟨(((h|h)|h)|h)|h,hp⟩
    . have:=h0 p h;omega
    . have:=h1 p h;omega
    . have:=h2 p h;omega
    . have:=h3 p h;omega
    . exact h
  . exact fun h=>⟨ac h,h4 p h⟩
 have hL:=bs D C E K A rfl rfl rfl rfl;have hR:=bs G e i B W02' U.symm Z.symm b3.symm a6.symm;have hA:=hf hL.1 hL.2.1 hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2;have hB:=hf hR.1 hR.2.1 hR.2.2.1 hR.2.2.2.1 hR.2.2.2.2;have d1:ap 1 (o H N r2 r3-1) D=ap 1 (o H N r2 r3-1) G:=by have h:=hA.1.symm.trans ((af (filter (f ·=0)) L).trans hB.1);rwa[←U,←Z,←b3,←a6] at h
 have T:ap (1+I D) (H+N+3+F C+F A) A=ap (1+I G) (H+N+3+F e+F W02') W02':=by have h:=hA.2.1.symm.trans ((af (filter (f ·=1)) L).trans hB.2.1);rwa[←U,←Z] at h
 have Q:ap (1+I D+I A) (H+2+F E) E=ap (1+I G+I W02') (H+2+F i) i:=by have h:=hA.2.2.1.symm.trans ((af (filter (f ·=2)) L).trans hB.2.2.1);rwa[←U] at h
 have b5:ap (H+2+F E) (H+N+3+F C) C=ap (H+2+F i) (H+N+3+F e) e:=by have h:=hA.2.2.2.1.symm.trans ((af (filter (f ·=3)) L).trans hB.2.2.2.1);rwa[←U,←Z] at h
 have b4:ap (H+N+3+F C+F A) (H+N+r2+4+F K) K=ap (H+N+3+F e+F W02') (H+N+r2+4+F B) B:=by have h:=hA.2.2.2.2.symm.trans ((af (filter (f ·=4)) L).trans hB.2.2.2.2);rwa[←U,←Z,←b3] at h
 have d3:D=G:=eZ _ _ D G (by unfold H N r2 r3 ai o;omega) (by unfold r3;rw[a6];unfold ai o;omega) d1;subst d3;have c1:F K=F B:=by unfold ai at a6;omega
 have bz:H+N+3+F C+F A=H+N+3+F e+F W02':=by have h1:=cG (1+I D) (H+N+3+F C+F A) A;rw[T] at h1;have d5:=aD (by omega) h1;have h2:=cG (1+I D) (H+N+3+F e+F W02') W02';rw[←T] at h2;have e0:=aD (by omega) h2;omega
 rw[bz] at T;have cs:A=W02':=eZ _ _ A W02' (by omega) (by omega) T;subst cs;have b7:F C=F e:=by omega
 have e1:I K=I B:=by unfold ah at b3;omega
 have e2:I E=I i:=by unfold ae at U;omega
 rw[←b7,←c1] at b4;have d0:K=B:=eZ _ _ K B (by omega) (by omega) b4;subst d0;have c0:H+2+F E=H+2+F i:=by have h1:=cG (1+I D+I A) (H+2+F E) E;rw[Q] at h1;have d5:=aD (by omega) h1;have h2:=cG (1+I D+I A) (H+2+F i) i;rw[←Q] at h2;have e0:=aD (by omega) h2;omega
 rw[c0] at Q;have d4:E=i:=eZ _ _ E i (by omega) (by omega) Q;subst d4;rw[←b7] at b5;have d2:C=e:=eZ _ _ C e (by omega) (by omega) b5;exact⟨rfl,d2,rfl,rfl,rfl⟩
lemma ib {i B U r3:ℕ} {T:Tri (o i B U r3)} (hT:dL i B U r3 T) (h02:fG i B U r3 T) :∃(Q N H a7 K:List Bool) (bz:ae Q H K=i) (c2:ag N H=B) (d0:ah N a7 K=U) (h5:ai Q a7=r3),O (by rw[bz,c2,d0,h5]) (bg Q N H a7 K)=T:=by
 obtain⟨⟨hm0,hm1,hm2,hm3,he0,he1,he2,he3⟩,ma⟩:=hT;let n:=o i B U r3;let P:bf (ℕ×ℕ):=T.1.image (fun d=>(d.1.val,d.2.val));have m5:P.card=i+B+U+r3+1:=by
  rw[cM]
  . rw[cV (by unfold o;omega:3<=o i B U r3) T];unfold o;omega
  . intro a b h;exact al (ad (af Prod.fst h)) (ad (af Prod.snd h))
 have Y:∀p∈P,∀q∈P,¬((p.1 < q.1/\q.1 < p.2/\p.2 < q.2)\/(q.1 < p.1/\p.1 < q.2/\q.2 < p.2)):=by intro p A q Z;obtain⟨k3,h₁,rfl⟩:=an A;obtain⟨j2,h₂,rfl⟩:=an Z;exact T.2.2.1 k3 h₁ j2 h₂
 let V:=P.filter (fun p=>1<=p.1/\p.1<=i/\i+B+U+4<=p.2/\p.2<=n-1);let C:=P.filter (fun p=>1<=p.1/\p.1<=i/\i+B+3<=p.2/\p.2<=i+B+U+2);let L:=P.filter (fun p=>1<=p.1/\p.1<=i/\i+2<=p.2/\p.2<=i+B+1);let a5:=P.filter (fun p=>i+2<=p.1/\p.1<=i+B+1/\i+B+3<=p.2/\p.2<=i+B+U+2);let X:=P.filter (fun p=>i+B+3<=p.1/\p.1<=i+B+U+2/\i+B+U+4<=p.2/\p.2<=n-1);obtain⟨c3,hf,⟨hi,hh⟩,⟨hj,hg⟩⟩:=h02;have G:C.Nonempty:=⟨(c3.1.val,c3.2.val),bd ⟨aL ⟨c3,hf,rfl⟩,hi,hh,hj,hg⟩⟩;have c0:L.Nonempty:=⟨(i,i+2),bd ⟨aL ⟨_,he1,rfl⟩,by omega,aw,aw,by omega⟩⟩
 have c1:X.Nonempty:=⟨(i+B+U+2,i+B+U+4),bd ⟨aL ⟨_,he3,rfl⟩,by omega,aw,aw,by unfold n o;omega⟩⟩
 have h7:P=V∪C∪L∪a5∪X:=by
  ext p;constructor
  . intro A;obtain⟨d,hl,rfl⟩:=an A;have ml:=gl ⟨hm0,hm1,hm2,hm3,he0,he1,he2,he3⟩ hl;have mo:=ma d hl;have h12:=(T.2.1 d hl).1;have k8:=d.2.isLt;have i1:¬(i+2<=d.1.val/\d.1.val<=i+B+1/\i+B+U+4<=d.2.val/\d.2.val<=n-1):=by
     rintro⟨a1,a2,b1,b2⟩;exact Y (c3.1.val,c3.2.val) (aL ⟨c3,hf,rfl⟩) (d.1.val,d.2.val) A (ab ⟨by omega,by omega,by omega⟩)
    simp only[bi,V,C,L,a5,X,bD];unfold n o at k8 i1 ⊢;by_cases h1:d.1.val<=i
    . by_cases h2:d.2.val<=i+B+1
      . left;left;right;exact⟨A,by omega,h1,by omega,h2⟩
      . by_cases h3:d.2.val<=i+B+U+2
        . left;left;left;right;exact⟨A,by omega,h1,by omega,h3⟩
        . left;left;left;left;exact⟨A,by omega,h1,by omega,by omega⟩
    . by_cases h1':d.1.val<=i+B+1
      . left;right;exact⟨A,by omega,h1',by omega,by omega⟩
      . right;exact⟨A,by omega,by omega,by omega,by omega⟩
  . intro A;simp only[bi,V,C,L,a5,X,bD] at A;rcases A with (((h|h)|h)|h)|h<;>exact h.1
 let xL:=(C.image Prod.fst).min' (G.image _);let xR:=(C.image Prod.fst).max' (G.image _);let zL:=(C.image Prod.snd).min' (G.image _);let zR:=(C.image Prod.snd).max' (G.image _);let yS:=(L.image Prod.snd).max' (c0.image _);let wS:=(X.image Prod.snd).max' (c1.image _);have b0:∀p∈C,∀q∈C,(p.1<=q.1/\q.2<=p.2)\/(q.1<=p.1/\p.2<=q.2):=by intro p A q Z;have h1:=(ar A).2;have h2:=(ar Z).2;have m6:=Y p (ar A).1 q (ar Z).1;omega
 obtain⟨g2,f3,i2⟩:=an (min'_mem _ (G.image Prod.fst));obtain⟨h6,f2,i3⟩:=an (max'_mem _ (G.image Prod.snd));have a4:(xL,zR)∈C:=by
  have h1:xL<=h6.1:=min'_le _ _ (aL ⟨h6,f2,rfl⟩);have h2:g2.2<=zR:=le_max' _ _ (aL ⟨g2,f3,rfl⟩);rcases b0 g2 f3 h6 f2 with ⟨_,hb⟩|⟨ha,_⟩
  . have:g2=(xL,zR):=al i2 (by omega);exact this▸f3
  . have:h6=(xL,zR):=al (by omega) i3;exact this▸f2
 obtain⟨h4,d2,i0⟩:=an (max'_mem _ (G.image Prod.fst));obtain⟨h0,d6,hz⟩:=an (min'_mem _ (G.image Prod.snd));have a6:(xR,zL)∈C:=by
  have h1:h0.1<=xR:=le_max' _ _ (aL ⟨h0,d6,rfl⟩);have h2:zL<=h4.2:=min'_le _ _ (aL ⟨h4,d2,rfl⟩);rcases b0 h4 d2 h0 d6 with ⟨ha,_⟩|⟨_,hb⟩
  . have:h0=(xR,zL):=al (by omega) hz;exact this▸d6
  . have:h4=(xR,zL):=al i0 (by omega);exact this▸d2
 obtain⟨m8,g1,mb⟩:=an (max'_mem _ (c0.image Prod.snd));obtain⟨m7,f1,mc⟩:=an (max'_mem _ (c1.image Prod.snd));have D:1<=xL/\xL<=xR/\xR<=i/\i+2<=yS/\yS<=i+B+1/\i+B+3<=zL/\zL<=zR/\zR<=i+B+U+2/\i+B+U+4<=wS/\wS<=n-1:=by have ha:=(ar a4).2;have hb:=(ar a6).2;have hc:=(ar g1).2;have hd:=(ar f1).2;have mg:xL<=xR:=min'_le _ _ (aL ⟨(xR,zL),a6,rfl⟩);have me:zL<=zR:=min'_le _ _ (aL ⟨(xL,zR),a4,rfl⟩);omega
 have b5:∀p∈V,1<=p.1/\p.1<=xL/\wS<=p.2/\p.2<=n-1:=by intro p A;have b3:=ar A;have g0:=Y p b3.1 (xL,zR) (ar a4).1;have k0:=Y p b3.1 m7 (ar f1).1;have mm:=(ar f1).2;omega
 have hk:∀p∈C,xL<=p.1/\p.1<=xR/\zL<=p.2/\p.2<=zR:=by intro p A;exact⟨min'_le _ _ (aL ⟨p,A,rfl⟩),le_max' _ _ (aL ⟨p,A,rfl⟩),min'_le _ _ (aL ⟨p,A,rfl⟩),le_max' _ _ (aL ⟨p,A,rfl⟩)⟩
 have b6:∀p∈L,xR<=p.1/\p.1<=i/\i+2<=p.2/\p.2<=yS:=by intro p A;have b3:=ar A;have g0:=Y p b3.1 (xR,zL) (ar a6).1;have m9:p.2<=yS:=le_max' (L.image Prod.snd) p.2 (aL ⟨p,A,rfl⟩);omega
 have b7:∀p∈a5,yS<=p.1/\p.1<=i+B+1/\i+B+3<=p.2/\p.2<=zL:=by intro p A;have b3:=ar A;have g0:=Y p b3.1 (xR,zL) (ar a6).1;have k0:=Y p b3.1 m8 (ar g1).1;have mn:=(ar g1).2;omega
 have b4:∀p∈X,zR<=p.1/\p.1<=i+B+U+2/\i+B+U+4<=p.2/\p.2<=wS:=by intro p A;have b3:=ar A;have g0:=Y p b3.1 (xL,zR) (ar a4).1;have m9:p.2<=wS:=le_max' (X.image Prod.snd) p.2 (aL ⟨p,A,rfl⟩);omega
 have bs:∀E:bf (ℕ×ℕ),(∀p∈E,p∈P)->(∀p∈E,∀q∈E,p.1 < q.2/\q.1 < p.2)->∀p∈E,∀q∈E,(p.1<=q.1/\q.2<=p.2)\/(q.1<=p.1/\p.2<=q.2):=by intro E hw k4 p A q Z;have m6:=Y p (hw p A) q (hw q Z);have hs:=k4 p A q Z;omega
 have mh:=e7 (by omega) (by omega) b5 (bs V (fun p h=>(ar h).1) (fun p A q Z=>by have:=b5 p A;have:=b5 q Z;omega))
 have mf:=e7 (by omega) (by omega) hk b0;have mi:=e7 (by omega) (by omega) b6 (bs L (fun p h=>(ar h).1) (fun p A q Z=>by have:=b6 p A;have:=b6 q Z;omega))
 have md:=e7 (by omega) (by omega) b7 (bs a5 (fun p h=>(ar h).1) (fun p A q Z=>by have:=b7 p A;have:=b7 q Z;omega))
 have mj:=e7 (by omega) (by omega) b4 (bs X (fun p h=>(ar h).1) (fun p A q Z=>by have:=b4 p A;have:=b4 q Z;omega))
 have m4:P.card<=V.card+C.card+L.card+a5.card+X.card:=by
  rw[h7]
  calc (V∪C∪L∪a5∪X).card
    <=(V∪C∪L∪a5).card+X.card:=card_union_le _ _
    _<=(V∪C∪L).card+a5.card+X.card:=by linarith[card_union_le (V∪C∪L) a5]
    _<=(V∪C).card+L.card+a5.card+X.card:=by linarith[card_union_le (V∪C) L]
    _<=V.card+C.card+L.card+a5.card+X.card:=by linarith[card_union_le V C]
 have fc:V.card=(xL-1)+(n-1-wS)+1:=by unfold n o at*;omega
 have d4:C.card=(xR-xL)+(zR-zL)+1:=by unfold n o at*;omega
 have d3:L.card=(i-xR)+(yS-(i+2))+1:=by unfold n o at*;omega
 have d1:a5.card=(i+B+1-yS)+(zL-(i+B+3))+1:=by unfold n o at*;omega
 have d5:X.card=(i+B+U+2-zR)+(wS-(i+B+U+4))+1:=by unfold n o at*;omega
 obtain⟨Q,hv,js,kc⟩:=e8 _ (by omega) (by omega) rfl b5 (bs V (fun p h=>(ar h).1) (fun p A q Z=>by have:=b5 p A;have:=b5 q Z;omega)) fc
 obtain⟨K,hm,hx,k6⟩:=e8 _ (by omega) (by omega) rfl hk b0 d4;obtain⟨H,k2,hu,k9⟩:=e8 _ (by omega) (by omega) rfl b6 (bs L (fun p h=>(ar h).1) (fun p A q Z=>by have:=b6 p A;have:=b6 q Z;omega)) d3
 obtain⟨N,k1,hy,ih⟩:=e8 _ (by omega) (by omega) rfl b7 (bs a5 (fun p h=>(ar h).1) (fun p A q Z=>by have:=b7 p A;have:=b7 q Z;omega)) d1
 obtain⟨a7,k5,ht,k7⟩:=e8 _ (by omega) (by omega) rfl b4 (bs X (fun p h=>(ar h).1) (fun p A q Z=>by have:=b4 p A;have:=b4 q Z;omega)) d5
 have g3:∀a b c d:ℕ,a<=b->b<=c->c<=d->a+(b-a)+(c-b)+(d-c)=d:=by intro a b c d _ _ _;omega
 have h8:∀a b c:ℕ,a<=b->b<=c->a+(b-a)+(c-b)=c:=by intro a b c _ _;omega
 have bz:ae Q H K=i:=by unfold ae;rw[hv,hm,k2];exact g3 1 xL xR i D.1 D.2.1 D.2.2.1
 have c2:ag N H=B:=by unfold ag;rw[hu,k1];have h:=h8 (i+2) yS (i+B+1) D.2.2.2.1 D.2.2.2.2.1;omega
 have d0:ah N a7 K=U:=by unfold ah;rw[hy,hx,k5];have h:=g3 (i+B+3) zL zR (i+B+U+2) D.2.2.2.2.2.1 D.2.2.2.2.2.2.1 D.2.2.2.2.2.2.2.1;omega
 have h5:ai Q a7=r3:=by
  unfold ai;rw[ht,js];have h:=h8 (i+B+U+4) wS (n-1) D.2.2.2.2.2.2.2.2.1 D.2.2.2.2.2.2.2.2.2;have hn':n-1=i+B+U+r3+3:=by unfold n o;omega
  rw[hn'] at h ⊢;omega
 refine⟨Q,N,H,a7,K,bz,c2,d0,h5,?_⟩
 apply cN;ext d;rw[aq,cp];have hn:(d.1.val,d.2.val)∈P↔d∈T.1:=by simp only[P,bc];exact⟨fun⟨e,he,h⟩=>by convert he;exact al (ad (af Prod.fst h).symm) (ad (af Prod.snd h).symm),fun h=>⟨d,h,rfl⟩⟩
 have cs:bI Q N H a7 K=ap 1 (n-1) Q∪ap xL zR K∪ ap xR yS H∪ap yS zL N∪ap zR wS a7:=by
  dsimp only[bI];have e0:o (ae Q H K) (ag N H) (ah N a7 K) (ai Q a7)-1=n-1:=by rw[bz,c2,d0,h5]
  have e1:1+I Q=xL:=by rw[hv];exact Nat.add_sub_of_le D.1
  have e3:1+I Q+I K=xR:=by rw[e1,hm];exact Nat.add_sub_of_le D.2.1
  have e4:ae Q H K+2+F H=yS:=by rw[bz,hu];exact Nat.add_sub_of_le D.2.2.2.1
  have e5:ae Q H K+ag N H+3+F N=zL:=by rw[bz,c2,hy];exact Nat.add_sub_of_le D.2.2.2.2.2.1
  have e2:ae Q H K+ag N H+3+F N+F K=zR:=by rw[e5,hx];exact Nat.add_sub_of_le D.2.2.2.2.2.2.1
  have e6:ae Q H K+ag N H+ah N a7 K+4+F a7=wS:=by rw[bz,c2,d0,ht];exact Nat.add_sub_of_le D.2.2.2.2.2.2.2.2.1
  rw[e0,e3,e1,e2,e4,e5,e6]
 rw[←hn,h7,kc,k6,k9,ih,k7,cs]
lemma et {e:Type*}:∀{s t u v:List e},s++t=u++v->(∃m:List e,s++m=u/\t=m++v)\/(∃m:List e,u++m=s/\m++t=v)
 | [],t,u,v,h=>ab ⟨u,rfl,by simpa using h⟩
 | a::s,t,[],v,h=>ac ⟨a::s,rfl,by simpa using h⟩
 | a::s,t,b::u,v,h=>by
  simp only[List.cons_append,ch] at h
  obtain⟨rfl,i⟩:=h
  rcases et i with ⟨m,hm1,hm2⟩|⟨m,hm1,hm2⟩
  . exact ab ⟨m,by simp[hm1],hm2⟩
  . exact ac ⟨m,by simp[hm1],hm2⟩
def P:List Bool->ℕ
 | []=>0
 | false::w=>P w
 | true::w=>min (I w) (1+P w)
lemma go:∀w:List Bool,P w<=I w
 | []=>aw
 | false::w=>by simp only[P,cb];exact (go w).trans (Nat.le_succ _)
 | true::w=>by simp only[P,cf];exact Nat.min_le_left _ _
lemma gp:∀w:List Bool,P w<=F w
 | []=>aw
 | false::w=>by simp only[P,bW];exact gp w
 | true::w=>by
  simp only[P,bP]
  exact (Nat.min_le_right _ _).trans (by have:=gp w;omega)
lemma de:∀(u v:List Bool),P (u++v)<=F u+I v
 | [],v=>by simpa using go v
 | false::u,v=>by simp only[List.cons_append,P,bW];exact de u v
 | true::u,v=>by
  simp only[List.cons_append,P,bP]
  exact (Nat.min_le_right _ _).trans (by have:=de u v;omega)
lemma d9:∀w:List Bool,∃u v:List Bool,u++v=w/\F u+I v=P w
 | []=>⟨[],[],rfl,rfl⟩
 | false::w=>by
  obtain⟨u,v,e,i⟩:=d9 w
  exact⟨false::u,v,by simp[e],by simpa[P] using i⟩
 | true::w=>by
  by_cases h:I w<=1+P w
  . refine⟨[],true::w,rfl,?_⟩
    simp only[P,dF,Nat.zero_add,cf];exact (Nat.min_eq_left h).symm
  . obtain⟨u,v,e,i⟩:=d9 w
    refine⟨true::u,v,by simp[e],?_⟩
    simp only[P,bP];rw[Nat.min_eq_right (by omega)];omega
lemma kp (w:List Bool):P (false::w)=P w:=rfl
lemma gq:∀w:List Bool,P (w++[true])=P w
 | []=>rfl
 | false::w=>by simpa[P] using gq w
 | true::w=>by simp[P,aX,gq w]
lemma gr (u:List Bool) (x:Bool) (v:List Bool):P (u++x::v)<=P (u++v)+1:=by
 obtain⟨s,t,e,i⟩:=d9 (u++v);rw[←i];rcases et e with ⟨m,rfl,rfl⟩|⟨m,rfl,rfl⟩
 . rw[df]
   calc P (s++(m++x::v))<=F s+I (m++x::v):=de _ _
     _<=F s+I (m++v)+1:=by rw[aX,aX];cases x;(simp;omega);simp
 . rw[show u++x::(m++t)=(u++x::m)++t by simp]
   calc P ((u++x::m)++t)<=F (u++x::m)+I t:=de _ _
     _<=F (u++m)+I t+1:=by rw[aT,aT];cases x;simp;(simp;omega)
lemma ic (u:List Bool) (x y:Bool) (v:List Bool) :P (u++x::y::v)<=P (u++y::x::v)+1:=by
 obtain⟨s,t,i,A⟩:=d9 (u++y::x::v);rw[←A];rcases et i with ⟨m,rfl,rfl⟩|⟨m,rfl,hm2⟩
 . rw[df]
   calc P (s++(m++x::y::v))<=F s+I (m++x::y::v):=de _ _
     _<=F s+I (m++y::x::v)+1:=by rw[aX,aX];cases x<;>cases y<;>simp
 . cases m with
   | nil=>
    simp only[dY] at hm2;rw[hm2]
    calc P (u++x::y::v)<=F u+I (x::y::v):=de _ _
      _<=F (u++[])+I (y::x::v)+1:=by cases x<;>cases y<;>simp
   | cons a m1=>
    simp only[List.cons_append,ch] at hm2;obtain⟨ha,e⟩:=hm2;subst a;cases m1 with
    | nil=>
     simp only[dY] at e;rw[e]
     calc P (u++x::y::v)<=F u+I (x::y::v):=de _ _
       _<=F (u++[y])+I (x::v)+1:=by rw[aT];cases x<;>cases y<;>(simp;omega)
    | cons b m2=>
     simp only[List.cons_append,ch] at e;obtain⟨hb,rfl⟩:=e;subst b;rw[show u++x::y::(m2++t)=(u++x::y::m2)++t by simp]
     calc P ((u++x::y::m2)++t)<=F (u++x::y::m2)+I t:=de _ _
       _<=F (u++y::x::m2)+I t+1:=by rw[aT,aT];cases x<;>cases y<;>simp
lemma kq (A B:List Bool):P (A++true::false::B)=1+P (A++B):=by
 apply cZ
 . obtain⟨s,t,C,D⟩:=d9 (A++B);rw[←D];rcases et C with ⟨m,rfl,rfl⟩|⟨m,rfl,rfl⟩
   . rw[df]
     calc P (s++(m++true::false::B))<=F s+I (m++true::false::B):=de _ _
       _=1+(F s+I (m++B)):=by rw[aX,aX];simp;omega
   . rw[show A++true::false::(m++t)=(A++true::false::m)++t by simp]
     calc P ((A++true::false::m)++t)<=F (A++true::false::m)+I t:=de _ _
       _=1+(F (A++m)+I t):=by rw[aT,aT];simp;omega
 . obtain⟨s,t,C,D⟩:=d9 (A++true::false::B);rw[←D];rcases et C with ⟨m,rfl,rfl⟩|⟨m,rfl,hm2⟩
   . have e:=de s (m++B);rw[←df] at e;rw[aX] at e ⊢;simp at*;omega
   . cases m with
     | nil=>simp only[dY] at hm2;rw[hm2];have e:=de A B;simp at*;omega
     | cons a m1=>
      simp only[List.cons_append,ch] at hm2;obtain⟨rfl,i⟩:=hm2;cases m1 with
      | nil=>simp only[dY] at i;rw[i];have e:=de A B;rw[aT];simp;omega
      | cons b m2=>simp only[List.cons_append,ch] at i;obtain⟨rfl,rfl⟩:=i;have e:=de (A++m2) t;rw[df] at e;rw[aT] at e ⊢;simp at*;omega
def aZ:Bool->List Bool->ℕ
 | _,[]=>0
 | m,x::w=>if x=m then aZ m w else 1+min (aZ m w) (aZ (!m) w)
def S (w:List Bool):ℕ:=min (aZ false w) (aZ true w)
lemma e9 (m:Bool) (w:List Bool):aZ m (m::w)=aZ m w:=by simp[aZ]
lemma eI (m:Bool) (w:List Bool):aZ m ((!m)::w)=1+S w:=by cases m<;>simp[aZ,S,Nat.min_comm]
lemma fa:∀(m:Bool) (w:List Bool),aZ (!m) (w.map (!·))=aZ m w
 | _,[]=>rfl
 | m,x::w=>by
  have h0:=fa false w
  have h1:=fa true w
  simp only[Bool.not_false,Bool.not_true] at h0 h1
  cases m<;>cases x<;>simp only[Bool.not_false,Bool.not_true,List.map_cons,aZ,↓reduceIte,Bool.false_eq_true,Bool.true_eq_false,h0,h1,Nat.min_comm]
lemma eJ:∀w:List Bool,aZ false w<=aZ true w+1/\aZ true w<=aZ false w+1
 | []=>⟨by simp[aZ],by simp[aZ]⟩
 | x::w=>by
  have e:=eJ w
  cases x<;>simp only[aZ,↓reduceIte,Bool.false_eq_true,Bool.true_eq_false,Bool.not_false,Bool.not_true]<;>omega
lemma ie (m:Bool) (w:List Bool):aZ m w<=S w+1:=by have:=eJ w;cases m<;>simp[S]<;>omega
lemma fH (m:Bool) (w:List Bool):S w<=aZ m w:=by cases m<;>simp[S]
lemma gs (x:Bool) (w:List Bool):S w<=S (x::w):=by cases x<;>simp only[S,aZ,↓reduceIte,Bool.false_eq_true,Bool.true_eq_false,Bool.not_false,Bool.not_true]<;>omega
lemma kr (x:Bool) (w:List Bool):S (x::w)<=S w+1:=by
 have:=eJ w
 cases x<;>simp only[S,aZ,↓reduceIte,Bool.false_eq_true,Bool.true_eq_false,Bool.not_false,Bool.not_true]<;>omega
lemma fb (m:Bool):∀(u:List Bool) (x:Bool) (v:List Bool),aZ m (u++x::v)<=aZ m (u++v)+1
 | [],x,v=>by
  have:=eJ v
  cases m<;>cases x<;>simp[aZ]<;>omega
 | a::u,x,v=>by
  by_cases e:a=m
  . subst e;simp only[List.cons_append,e9];exact fb a u x v
  . have ha:a=!m:=by cases m<;>cases a<;>simp_all
    subst ha;simp only[List.cons_append,eI,S];have h0:=fb false u x v;have h1:=fb true u x v;omega
lemma fd (m:Bool):∀(u:List Bool) (x y:Bool) (v:List Bool),aZ m (u++x::y::v)<=aZ m (u++y::x::v)+1
 | [],x,y,v=>by
  have A:=gs m v
  have i:=kr m v
  have B:=eJ v
  cases m<;>cases x<;>cases y<;>simp[aZ,S] at A i B ⊢<;>omega
 | a::u,x,y,v=>by
  by_cases e:a=m
  . subst e;simp only[List.cons_append,e9];exact fd a u x y v
  . have ha:a=!m:=by cases m<;>cases a<;>simp_all
    subst ha;simp only[List.cons_append,eI,S];have h0:=fd false u x y v;have h1:=fd true u x y v;omega
lemma gu (m:Bool):∀(r:ℕ) (w:List Bool),aZ m (List.replicate r m++w)=aZ m w
 | 0,_=>rfl
 | r+1,w=>by simp[dc,e9,gu m r w]
lemma fI (x:Bool) (r:ℕ) (hr:1<=r) (w:List Bool) :S (List.replicate r x++(!x)::w)=1+S w:=by
 have i:∀k:ℕ,S w<=S (List.replicate k x++(!x)::w):=by
  intro k;induction k with
  | zero=>exact gs (!x) w
  | succ k A=>rw[dc,List.cons_append];exact A.trans (gs x _)
 obtain⟨e,rfl⟩:∃e,r=e+1:=⟨r-1,by omega⟩
 have h1:aZ x (List.replicate (e+1) x++(!x)::w)=1+S w:=by rw[gu,eI]
 have h2:aZ (!x) (List.replicate (e+1) x++(!x)::w)=1+S (List.replicate e x++(!x)::w):=by cases x<;>simp[dc,aZ,S,Nat.min_comm]
 have h3:=i e;cases x<;>simp only[S,Bool.not_false,Bool.not_true] at h1 h2 h3 ⊢<;>omega
lemma ig (x:Bool) (r:ℕ):S (List.replicate r x)=0:=by
 have h:aZ x (List.replicate r x)=0:=by simpa[aZ] using gu x r []
 have e:=fH x (List.replicate r x);omega
def da:ℕ->bf (List Bool)
 | 0=>{[]}
 | k+1=>(da k).image (List.cons false)∪(da k).image (List.cons true)
lemma eK {k:ℕ} {w:List Bool}:w∈da k↔w.length=k:=by
 induction k generalizing w with
 | zero=>simp[da]
 | succ k e=>
  simp only[da,bi,bc,e];constructor
  . rintro (⟨u,rfl,rfl⟩|⟨u,rfl,rfl⟩)<;>simp
  . intro h;cases w with
    | nil=>simp at h
    | cons b u=>cases b<;>[left;right]<;>exact⟨u,by simpa using h,rfl⟩
def aJ (L:ℕ):bf (List Bool):=(range (L+1)).biUnion da
lemma cH {L:ℕ} {w:List Bool}:w∈aJ L↔w.length<=L:=by simp only[aJ,mem_biUnion,bq,eK];exact⟨fun⟨k,hk,hlen⟩=>by omega,fun h=>⟨w.length,by omega,rfl⟩⟩
lemma ii:aJ 0={[]}:=by ext w;simp[cH]
lemma ks (L:ℕ) :aJ (L+1)=insert [] ((aJ L).image (List.cons false)∪(aJ L).image (List.cons true)):=by
 ext w;simp only[cH,aQ,bi,bc];cases w with
 | nil=>simp
 | cons b u=>cases b<;>simp
lemma ij (L:ℕ) (f:List Bool->ℝ) :∑w∈aJ (L+1),f w=f []+(∑w∈aJ L,f (false::w))+(∑w∈aJ L,f (true::w)):=by
 rw[ks,sum_insert]
 . rw[sum_union]
   . rw[sum_image (fun _ _ _ _ h=>(List.cons.inj h).2),
      sum_image (fun _ _ _ _ h=>(List.cons.inj h).2)]
     ring
   . exact dg.mpr fun w h1 h2=>by
      obtain⟨_,_,rfl⟩:=an h1;obtain⟨_,_,h⟩:=an h2;simp at h
 . simp
lemma ik (L:ℕ) {a b:ℝ} (ha:0<=a) (hb:0<=b) (C:a+b < 1) :∑w∈aJ L,a^(I w)*b^(F w)<=(1-a-b)⁻¹:=by
 have e:0 < 1-a-b:=by linarith
 induction L with
 | zero=>rw[ii,sum_singleton];simp only[dM,dF,pow_zero,mul_one];exact (one_le_inv₀ e).mpr (by linarith)
 | succ L D=>
  rw[ij];have h0:a^I []*b^F []=1:=by simp
  have A:∑w∈aJ L,a^I (false::w)*b^F (false::w)=a*∑w∈aJ L,a^I w*b^F w:=by rw[mul_sum];refine sum_congr rfl fun w _=>?_;simp only[cb,bW,pow_succ];ring
  have B:∑w∈aJ L,a^I (true::w)*b^F (true::w)=b*∑w∈aJ L,a^I w*b^F w:=by rw[mul_sum];refine sum_congr rfl fun w _=>?_;simp only[cf,bP,pow_succ];ring
  rw[h0,A,B];have i:1+a*(1-a-b)⁻¹+b*(1-a-b)⁻¹=(1-a-b)⁻¹:=by field_simp[e.ne'];ring
  nlinarith
def ck:ℕ->List Bool->ℕ
 | _,[]=>0
 | d,false::w=>ck (d+1) w
 | 0,true::w=>ck 0 w
 | d+1,true::w=>1+ck d w
lemma fJ:∀(w:List Bool) (d:ℕ),ck d w=P (w.reverse++List.replicate d false)
 | [],d=>by
  simp only[ck,List.reverse_nil,dY]
  have h0:=gp (List.replicate d false)
  have e:F (List.replicate d false)=0:=by simp[F,List.count_replicate]
  omega
 | false::w,d=>by
  simp only[ck,List.reverse_cons,df,List.singleton_append];rw[fJ w (d+1),dc]
 | true::w,0=>by
  simp only[ck,List.reverse_cons,List.replicate_zero,dP];rw[gq,fJ w 0,List.replicate_zero,dP]
 | true::w,d+1=>by
  simp only[ck,List.reverse_cons,df,List.singleton_append,dc];rw[kq w.reverse (List.replicate d false),fJ w d]
lemma kt (L:ℕ) {z a b:ℝ} (hz:0 < z) (ha:0<=a) (hb:0<=b) (T:b<=1/2) (C:1<=2*z*b) (B:0 < 1/2-2*z*a*b) :∑w∈aJ L,z^(P w)*a^(I w)*b^(F w)<=(1/2-2*z*a*b)⁻¹:=by
 let R:ℝ:=2*z*b;let q:ℝ:=1/2-2*z*a*b;have N:∀(K d:ℕ),∑w∈aJ K,z^(ck d w)*a^(I w)*b^(F w)<=R^d*q⁻¹:=by
  intro K;induction K with
  | zero=>intro d;rw[ii,sum_singleton];simp only[ck,dM,dF,pow_zero,mul_one];have h1:1<=R^d:=one_le_pow₀ C;have h2:1<=q⁻¹:=(one_le_inv₀ B).mpr (by nlinarith);nlinarith
  | succ K A=>
   intro d;rw[ij];have h0:z^ck d []*a^I []*b^F []=1:=(by simp[ck]);have U:∑w∈aJ K,z^ck d (false::w)*a^I (false::w)*b^F (false::w)=a*∑w∈aJ K,z^ck (d+1) w*a^I w*b^F w:=by rw[mul_sum];refine sum_congr rfl fun w _=>?_;simp only[ck,cb,bW,pow_succ];ring
   cases d with
   | zero=>
    have D:∑w∈aJ K,z^ck 0 (true::w)*a^I (true::w)*b^F (true::w)=b*∑w∈aJ K,z^ck 0 w*a^I w*b^F w:=by rw[mul_sum];refine sum_congr rfl fun w _=>?_;simp only[ck,cf,bP,pow_succ];ring
    rw[h0,U,D,pow_zero,one_mul];have h1:=A 1;have h2:=A 0;rw[pow_one] at h1;rw[pow_zero,one_mul] at h2;have a7:1+a*(R*q⁻¹)+b*q⁻¹<=q⁻¹:=by
     have e:q≠0:=B.ne';rw[show 1+a*(R*q⁻¹)+b*q⁻¹=(q+a*R+b)*q⁻¹ by field_simp[e]]
     have Y:q+a*R+b<=1:=(by dsimp[q,R];linarith);have X:0<=q⁻¹:=inv_nonneg.mpr B.le;nlinarith
    nlinarith
   | succ d=>
    have D:∑w∈aJ K,z^ck (d+1) (true::w)*a^I (true::w)*b^F (true::w)=(z*b)*∑w∈aJ K,z^ck d w*a^I w*b^F w:=by rw[mul_sum];refine sum_congr rfl fun w _=>?_;simp only[ck,cf,bP,pow_add,pow_succ];ring
    rw[h0,U,D];have h1:=A (d+2);have h2:=A d;have b0:1<=R^(d+1):=one_le_pow₀ C;have i:a*R^2+z*b=(1-q)*R:=(by dsimp[q,R];ring);have V:1+a*(R^(d+2)*q⁻¹)+(z*b)*(R^d*q⁻¹)<=R^(d+1)*q⁻¹:=(by have e:q≠0:=B.ne';have G:a*(R^(d+2)*q⁻¹)+(z*b)*(R^d*q⁻¹)=(a*R^2+z*b)*(R^d*q⁻¹):=(by ring);rw[add_assoc,G,i];have H:(1-q)*R*(R^d*q⁻¹)=(1-q)*(R^(d+1)*q⁻¹):=(by rw[pow_succ];ring);rw[H];have a5:R^(d+1)+(1-q)*(R^(d+1)*q⁻¹)=R^(d+1)*q⁻¹:=(by field_simp[e];ring);linarith);have a6:0<=z*b:=(by positivity);nlinarith
 have E:∑w∈aJ L,z^(P w)*a^(I w)*b^(F w)=∑w∈aJ L,z^(ck 0 w)*a^(I w)*b^(F w):=by
  refine sum_bij (fun w _=>w.reverse) (fun w Q=>cH.mpr (by rw[List.length_reverse];exact cH.mp Q)) (fun Z _ a4 _ h=>List.reverse_injective h) (fun w Q=>⟨w.reverse,cH.mpr (by rw[List.length_reverse];exact cH.mp Q),List.reverse_reverse w⟩) (fun w _=>by
    have hp:ck 0 w.reverse=P w:=(by simpa using fJ w.reverse 0);have hf:I w.reverse=I w:=(by simp[I]);have ht:F w.reverse=F w:=(by simp[F]);rw[hp,hf,ht])
 rw[E];simpa[q] using N L 0
lemma il (L:ℕ) {z a b:ℝ} (hz:0<=z) (Z:0<=a) (ha:a<=1/2) (a4:0<=b) (hb:b<=1/2) (hQ:z*(a*b*((1-a)⁻¹+(1-b)⁻¹)) < 1) :∑w∈aJ L,z^(S w)*a^(I w)*b^(F w)<=3*(1-z*(a*b*((1-a)⁻¹+(1-b)⁻¹)))⁻¹:=by
 let e:List Bool->ℝ:=fun w=>z^(S w)*a^(I w)*b^(F w);have i:∀w,0<=e w:=fun w=>by dsimp[e];positivity
 have A:∀s₁ s₂:bf (List Bool),∑w∈s₁∪s₂,e w<=(∑w∈s₁,e w)+(∑w∈s₂,e w):=by
  intro s₁ s₂
  have:=sum_union_inter (s₁:=s₁) (s₂:=s₂) (f:=e)
  have e0:0<=∑w∈s₁∩s₂,e w:=sum_nonneg fun _ _=>i _;linarith
 have K:∀(x:List Bool) (s:bf (List Bool)),∑w∈insert x s,e w<=e x+∑w∈s,e w:=by
  intro x s;by_cases hx:x∈s
  . rw[insert_eq_of_mem hx];linarith[i x]
  . rw[sum_insert hx]
 have B:∀(s:bf ℕ) (g:ℕ->bf (List Bool)),∑w∈s.biUnion g,e w<=∑k∈s,∑w∈g k,e w:=by
  intro s g;induction s using Finset.induction_on with
  | empty=>simp
  | insert k s hk X=>rw[biUnion_insert,sum_insert hk];linarith[A (g k) (s.biUnion g),X]
 have b0:0 < 1-a:=by linarith
 have a6:0 < 1-b:=by linarith
 have E:∀(r:ℝ) (a5:0<=r) (c2:r < 1) (N:ℕ),∑k∈range N,r^(k+1)<=r*(1-r)⁻¹:=by
  intro r a5 c2 N;have b3:0 < 1-r:=by linarith
  have d1:(1-r)*∑k∈range N,r^(k+1)=r-r^(N+1):=by
   induction N with
   | zero=>simp
   | succ N X=>rw[sum_range_succ,mul_add,X,pow_succ];ring
  have d2:0<=r^(N+1):=pow_nonneg a5 _;rw[le_mul_inv_iff₀ b3];linarith
 let D:bf (List Bool):=
  insert [] ((range L).image (fun k=>List.replicate (k+1) false)∪ (range L).image (fun k=>List.replicate (k+1) true))
 let C:bf (List Bool):=
  (range L).biUnion fun k=>
   (aJ L).image fun u=>List.replicate (k+1) false++true::u
 let G:bf (List Bool):=
  (range L).biUnion fun k=>
   (aJ L).image fun u=>List.replicate (k+1) true++false::u
 have b7:aJ L⊆D∪C∪G:=by
  intro w hw;have hlen:w.length<=L:=cH.mp hw;cases w with
  | nil=>exact bJ _ (bJ _ (cl _ _))
  | cons x bs=>
   have Y:∀(u:List Bool),(∃m:ℕ,u=List.replicate m x)\/(∃m:ℕ,∃v:List Bool,u=List.replicate m x++(!x)::v):=by
    intro u;induction u with
    | nil=>left;exact⟨0,rfl⟩
    | cons y u X=>
     by_cases c1:y=x
     . subst c1;rcases X with ⟨m,rfl⟩|⟨m,v,rfl⟩
       . left;exact⟨m+1,by simp[dc]⟩
       . right;exact⟨m+1,v,by simp[dc]⟩
     . right;exact⟨0,u,by cases x<;>cases y<;>simp_all⟩
   rcases Y bs with ⟨m,rfl⟩|⟨m,v,rfl⟩
   . have hm:m < L:=by simp at hlen;omega
     apply bJ;apply bJ;apply ca;cases x
     . exact bJ _ (aL ⟨m,bq.mpr hm,rfl⟩)
     . exact bR _ (aL ⟨m,bq.mpr hm,rfl⟩)
   . have cs:m+1+(v.length+1)<=L:=by simp at hlen;omega
     cases x
     . apply bJ;apply bR;refine mem_biUnion.mpr ⟨m,bq.mpr (by omega),aL ⟨v,cH.mpr (by omega),rfl⟩⟩
     . apply bR;refine mem_biUnion.mpr ⟨m,bq.mpr (by omega),aL ⟨v,cH.mpr (by omega),rfl⟩⟩
 let H:ℝ:=∑w∈aJ L,e w;have b6:∑w∈D,e w<=3:=by
  have h1:∑w∈D,e w<=e []+(∑k∈range L,e (List.replicate (k+1) false))+(∑k∈range L,e (List.replicate (k+1) true)):=by have d3:=K [] ((range L).image (fun k=>List.replicate (k+1) false)∪ (range L).image (fun k=>List.replicate (k+1) true));have hu1:=A ((range L).image (fun k=>List.replicate (k+1) false)) ((range L).image (fun k=>List.replicate (k+1) true));have him1:=sum_image_le_of_nonneg (f:=e) (g:=fun k=>List.replicate (k+1) false) (s:=range L) (fun _ _=>i _);have him2:=sum_image_le_of_nonneg (f:=e) (g:=fun k=>List.replicate (k+1) true) (s:=range L) (fun _ _=>i _);linarith
  have d0:e []=1:=by simp[e,S,aZ]
  have d5:∑k∈range L,e (List.replicate (k+1) false)=∑k∈range L,a^(k+1):=sum_congr rfl fun k _=>by simp[e,ig,I,F,List.count_replicate]
  have d4:∑k∈range L,e (List.replicate (k+1) true)=∑k∈range L,b^(k+1):=sum_congr rfl fun k _=>by simp[e,ig,I,F,List.count_replicate]
  have c0:a*(1-a)⁻¹<=1:=by rw[mul_inv_le_iff₀ b0];linarith
  have bz:b*(1-b)⁻¹<=1:=by rw[mul_inv_le_iff₀ a6];linarith
  have d6:=(E a Z (by linarith) L).trans c0;have hgt:=(E b a4 (by linarith) L).trans bz;linarith
 have b5:∑w∈C,e w<=(z*a*b*(1-a)⁻¹)*H:=by
  calc ∑w∈C,e w
    <=∑k∈range L,∑w∈(aJ L).image (fun u=>List.replicate (k+1) false++true::u),e w:=B _ _
    _<=∑k∈range L,∑u∈aJ L,e (List.replicate (k+1) false++true::u):=sum_le_sum fun k _=>sum_image_le_of_nonneg (fun _ _=>i _)
    _=(∑k∈range L,a^(k+1))*(z*b*H):=by rw[sum_mul];refine sum_congr rfl fun k _=>?_;dsimp only[H];rw[←mul_assoc,mul_sum];refine sum_congr rfl fun u _=>?_;dsimp only[e];have Q:=fI false (k+1) (by omega) u;simp only[Bool.not_false] at Q;have U:I (List.replicate (k+1) false)=k+1:=(by simp[I]);have V:F (List.replicate (k+1) false)=0:=(by simp[F,List.count_replicate]);rw[Q,aX,aT,cf,bP,U,V];simp only[zero_add,pow_add,pow_succ];ring
    _<=(a*(1-a)⁻¹)*(z*b*H):=by have T:0<=z*b*H:=mul_nonneg (mul_nonneg hz a4) (sum_nonneg fun _ _=>i _);exact dX (E a Z (by linarith) L) T
    _=(z*a*b*(1-a)⁻¹)*H:=by ring
 have a7:∑w∈G,e w<=(z*a*b*(1-b)⁻¹)*H:=by
  calc ∑w∈G,e w
    <=∑k∈range L,∑w∈(aJ L).image (fun u=>List.replicate (k+1) true++false::u),e w:=B _ _
    _<=∑k∈range L,∑u∈aJ L,e (List.replicate (k+1) true++false::u):=sum_le_sum fun k _=>sum_image_le_of_nonneg (fun _ _=>i _)
    _=(∑k∈range L,b^(k+1))*(z*a*H):=by rw[sum_mul];refine sum_congr rfl fun k _=>?_;dsimp only[H];rw[←mul_assoc,mul_sum];refine sum_congr rfl fun u _=>?_;dsimp only[e];have Q:=fI true (k+1) (by omega) u;simp only[Bool.not_true] at Q;have U:I (List.replicate (k+1) true)=0:=(by simp[I,List.count_replicate]);have V:F (List.replicate (k+1) true)=k+1:=(by simp[F]);rw[Q,aX,aT,cb,bW,U,V];simp only[zero_add,pow_add,pow_succ];ring
    _<=(b*(1-b)⁻¹)*(z*a*H):=by have T:0<=z*a*H:=mul_nonneg (mul_nonneg hz Z) (sum_nonneg fun _ _=>i _);exact dX (E b a4 (by linarith) L) T
    _=(z*a*b*(1-b)⁻¹)*H:=by ring
 have c3:H<=3+(z*(a*b*((1-a)⁻¹+(1-b)⁻¹)))*H:=by have h1:H<=∑w∈D∪C∪G,e w:=sum_le_sum_of_subset_of_nonneg b7 (fun _ _ _=>i _);have h2:=A (D∪C) G;have h3:=A D C;linarith
 have b4:0 < 1-z*(a*b*((1-a)⁻¹+(1-b)⁻¹)):=by linarith
 rw[le_mul_inv_iff₀ b4];linarith
def cI:ℕ->bf (List Bool)
 | 0=>{[]}
 | n+1=>
  (range (n+1)).attach.biUnion fun i=>
   (cI i.1).biUnion fun u=>
    (cI (n-i.1)).image fun v=>true::u++false::v
termination_by n=>n
decreasing_by
 . have:=bq.mp i.2;omega
 . omega
lemma im:cI 0={[]}:=by rw[cI]
lemma ku {n:ℕ} {w:List Bool} :w∈cI (n+1)↔ ∃i < n+1,∃u∈cI i,∃v∈cI (n-i),w=true::u++false::v:=by rw[cI];simp only[mem_biUnion,mem_attach,true_and,Subtype.exists,bq,bc];exact⟨fun⟨i,hi,u,hu,v,hv,h⟩=>⟨i,hi,u,hu,v,hv,h.symm⟩,fun⟨i,hi,u,hu,v,hv,h⟩=>⟨i,hi,u,hu,v,hv,h.symm⟩⟩
lemma fK:∀(n:ℕ) {w:List Bool},w∈cI n->I w=n/\F w=n/\∀p q:List Bool,p++q=w->I p<=F p:=by
 intro n;induction n using Nat.strongRecOn with
 | ind n H=>
  cases n with
  | zero=>intro w B;rw[im,bo] at B;subst B;exact⟨rfl,rfl,fun p q h=>by cases p<;>simp at h ⊢⟩
  | succ n=>
   intro w B;obtain⟨i,hi,u,hu,v,hv,rfl⟩:=ku.mp B;obtain⟨e,A,Q⟩:=H i (by omega) hu;obtain⟨L,G,N⟩:=H (n-i) (by omega) hv;refine⟨by simp[aX,e,L];omega,by simp[aT,A,G];omega,?_⟩
   intro p q C;cases p with
   | nil=>simp
   | cons b T=>
    simp only[List.cons_append,ch] at C;obtain⟨rfl,D⟩:=C;rcases et D with ⟨m,hm1,_⟩|⟨m,rfl,hm2⟩
    . have:=Q T m hm1;simp;omega
    . cases m with
      | nil=>simp[e,A]
      | cons b2 K=>
       simp only[List.cons_append,ch] at hm2;obtain⟨rfl,E⟩:=hm2
       have:=N K q E
       simp[aX,aT,e,A];omega
lemma kv {n:ℕ} {w:List Bool} (B:w∈cI n):P w=n:=by
 obtain⟨A,_,i⟩:=fK n B;apply cZ
 . rw[←A];exact go w
 . obtain⟨u,v,e,C⟩:=d9 w;have h1:=i u v e;have h2:I u+I v=I w:=(by rw[←aX,e]);omega
lemma io {B A:ℕ} {e D i C:List Bool} (K:e∈cI B) (L:i∈cI A) (T:true::e++false::D=true::i++false::C) :B=A/\e=i/\D=C:=by
 obtain⟨G,N,Q⟩:=fK B K;obtain⟨H,V,U⟩:=fK A L;have heq':e++false::D=i++false::C:=(List.cons.inj T).2;rcases et heq' with ⟨m,rfl,hm2⟩|⟨m,rfl,hm2⟩
 . cases m with
   | nil=>simp only[dP,dY,ch] at hm2 H ⊢;exact⟨G.symm.trans H,trivial,hm2.2⟩
   | cons a m'=>simp only[List.cons_append,ch] at hm2;obtain⟨rfl,_⟩:=hm2;have E:=U (e++[false]) m' (by simp);simp[aX,aT,G,N] at E
 . cases m with
   | nil=>simp only[dP,dY,ch] at hm2 G ⊢;exact⟨G.symm.trans H,trivial,hm2.2⟩
   | cons a m'=>simp only[List.cons_append,ch] at hm2;obtain⟨rfl,_⟩:=hm2;have E:=Q (i++[false]) m' (by simp);simp[aX,aT,H,V] at E
lemma kw (n:ℕ):(cI n).card=aS n:=by
 induction n using Nat.strongRecOn with
 | ind n L=>
  cases n with
  | zero=>rw[im];simp[aS]
  | succ n=>
   rw[cI,aS,card_biUnion]
   . have H:∑i∈(range (n+1)).attach,
      ((cI i.1).biUnion fun u=>(cI (n-i.1)).image fun v=>true::u++false::v).card=
      ∑i∈(range (n+1)).attach,aS i.1*aS (n-i.1):=by
      refine sum_congr rfl fun i _=>?_;have hi':i.1 < n+1:=bq.mp i.2;rw[card_biUnion]
      . have:∀u∈cI i.1,
         ((cI (n-i.1)).image (fun v=>true::u++false::v)).card=aS (n-i.1):=by
         intro u _;rw[cM]
         . exact L (n-i.1) (by omega)
         . intro C B h;exact (List.cons.inj (List.append_cancel_left (List.cons.inj h).2)).2
        rw[sum_congr rfl this,sum_const,smul_eq_mul,L i.1 (by omega)]
      . intro G e K A D;refine dg.mpr fun w h1 h2=>?_;obtain⟨C,_,rfl⟩:=an h1;obtain⟨B,_,E⟩:=an h2;exact D (io e A E.symm).2.1
     rw[H,sum_attach (range (n+1)) (fun i=>aS i*aS (n-i)),←Fin.sum_univ_eq_sum_range (fun i=>aS i*aS (n-i))]
   . intro U _ T _ D;refine dg.mpr fun w h1 h2=>?_;obtain⟨G,e,N⟩:=mem_biUnion.mp h1;obtain⟨C,_,rfl⟩:=an N;obtain⟨K,A,Q⟩:=mem_biUnion.mp h2;obtain⟨B,_,E⟩:=an Q;exact D (cN (io e A E.symm).1)
def dG:ℕ->ℕ->bf (List ℕ)
 | 0,0=>{[]}
 | _+1,0=>∅
 | S,1=>if 1<=S then {[S]} else ∅
 | S,k+2=>
  (Icc 1 (S-1)).biUnion fun r=>
   (dG (S-r) (k+1)).image (List.cons r)
lemma en:∀(k S:ℕ) {e:List ℕ},e∈dG S k->e.length=k/\e.sum=S/\∀r∈e,1<=r
 | 0,0,e,h=>by simp[dG] at h;subst h;simp
 | 0,_+1,_,h=>by simp[dG] at h
 | 1,S,e,h=>by
  simp only[dG] at h
  split_ifs at h with h1
  . simp at h;subst h;simp[h1]
  . simp at h
 | k+2,S,e,h=>by
  simp only[dG,mem_biUnion,mem_Icc,bc] at h
  obtain⟨r,⟨B,D⟩,E,A,rfl⟩:=h
  obtain⟨hlen,i,hall⟩:=en (k+1) (S-r) A
  refine⟨by simp[hlen],by simp[i];omega,?_⟩
  intro x C;rcases List.mem_cons.mp C with rfl|hxt;exact B;exact hall x hxt
lemma ip (k:ℕ):∀m:ℕ,∑j∈range (m+1),choose (k+j) k=choose (k+m+1) (k+1)
 | 0=>by simp
 | m+1=>by
  rw[sum_range_succ,ip k m]
  have h:choose (k+m+2) (k+1)=choose (k+m+1) k+choose (k+m+1) (k+1):=Nat.choose_succ_succ (k+m+1) k
  have e:k+(m+1)=k+m+1:=by omega
  have i:k+(m+1)+1=k+m+2:=by omega
  rw[i,e,h];omega
lemma gv:∀(k S:ℕ),1<=k->k<=S->(dG S k).card=choose (S-1) (k-1)
 | 0,_,hk,_=>by omega
 | 1,S,_,A=>by simp[dG,A]
 | k+2,S,_,A=>by
  rw[dG,card_biUnion]
  . have i:∀r∈Icc 1 (S-1),
     ((dG (S-r) (k+1)).image (List.cons r)).card=
     if r<=S-(k+1) then choose (S-r-1) k else 0:=by
     intro r hr;rw[cM _ (fun _ _ h=>(List.cons.inj h).2)];split_ifs with U
     . have:=gv (k+1) (S-r) (by omega) (by omega);simpa using this
     . apply dh.mpr;apply eq_empty_iff_forall_notMem.mpr;intro e B;have ⟨hl,G,hall⟩:=en (k+1) (S-r) B;have K:e.length<=e.sum:=by
        clear B hl G;induction e with
        | nil=>simp
        | cons a Y Q=>simp only[bY,List.sum_cons];have ha:=hall a dO;have V:=Q (fun x T=>hall x (List.mem_cons_of_mem _ T));omega
       omega
    rw[sum_congr rfl i,←sum_filter];have H:(Icc 1 (S-1)).filter (fun r=>r<=S-(k+1))=Icc 1 (S-(k+1)):=(by ext r;simp only[bD,mem_Icc];omega);rw[H];have C:∑r∈Icc 1 (S-(k+1)),choose (S-r-1) k=∑j∈range (S-k-1),choose (k+j) k:=by refine sum_bij (fun r _=>S-r-1-k) (fun r hr=>bq.mpr (by simp only[mem_Icc] at hr;omega)) (fun D h1 E h2 X=>by simp only[mem_Icc] at h1 h2;omega) (fun j L=>⟨S-1-k-j,mem_Icc.mpr (by simp only[bq] at L;omega),by simp only[bq] at L;omega⟩) (fun r hr=>by simp only[mem_Icc] at hr;congr 1;omega)
    rw[C];have G:S-k-1=(S-k-2)+1:=(by omega);rw[G,ip k (S-k-2)];congr 1;omega
  . intro D _ E _ N;refine dg.mpr fun e h1 h2=>?_;obtain⟨_,_,rfl⟩:=an h1;obtain⟨_,_,h⟩:=an h2;exact N (List.cons.inj h).1.symm
def cJ:List Bool->List ℕ->List ℕ->List Bool
 | [],_,_=>[]
 | false::bs,r::rs,ss=>List.replicate r false++true::cJ bs rs ss
 | true::bs,rs,s::ss=>List.replicate s true++false::cJ bs rs ss
 | _,_,_=>[]
lemma gw:∀(e:List Bool) (C B:List ℕ),C.length=I e->B.length=F e->(∀r∈C,1<=r)->(∀s∈B,1<=s)->
 let w:=cJ e C B
 I w=C.sum+F e/\F w=I e+B.sum/\S w=e.length
 | [],[],[],_,_,_,_=>by simp[cJ,S,aZ]
 | false::e,r::C,B,i,A,G,hs1=>by
  have D:=gw e C B (by simpa using i) (by simpa using A) (fun x L=>G x (List.mem_cons_of_mem _ L)) hs1
  have hr:=G r dO
  dsimp only at D ⊢
  rw[cJ]
  refine⟨?_,?_,?_⟩
  . rw[aX,cf,D.1];have K:I (List.replicate r false)=r:=(by simp[I]);simp[K];omega
  . rw[aT,bP,D.2.1];have H:F (List.replicate r false)=0:=(by simp[F,List.count_replicate]);simp[H];omega
  . have E:=fI false r hr (cJ e C B);simp only[Bool.not_false] at E;rw[E,D.2.2];simp;omega
 | true::e,C,s::B,i,A,G,hs1=>by
  have D:=gw e C B (by simpa using i) (by simpa using A) G (fun x L=>hs1 x (List.mem_cons_of_mem _ L));have N:=hs1 s dO;dsimp only at D ⊢;rw[cJ];refine⟨?_,?_,?_⟩
  . rw[aX,cb,D.1];have K:I (List.replicate s true)=0:=(by simp[I,List.count_replicate]);simp[K];omega
  . rw[aT,bW,D.2.1];have H:F (List.replicate s true)=s:=(by simp[F]);simp[H];omega
  . have E:=fI true s N (cJ e C B);simp only[Bool.not_true] at E;rw[E,D.2.2];simp;omega
 | [],_::_,_,i,_,_,_=>by simp at i
 | [],_,_::_,_,A,_,_=>by simp at A
 | false::_,[],_,i,_,_,_=>by simp at i
 | true::_,_,[],_,A,_,_=>by simp at A
lemma iq {x:Bool} {i e:ℕ} {A B:List Bool} (h:List.replicate i x++(!x)::A=List.replicate e x++(!x)::B) :i=e/\A=B:=by
 induction i generalizing e with
 | zero=>
  cases e with
  | zero=>exact⟨rfl,(List.cons.inj h).2⟩
  | succ e=>simp only[List.replicate_zero,dY,dc,List.cons_append,ch] at h;cases x<;>simp at h
 | succ i D=>
  cases e with
  | zero=>simp only[List.replicate_zero,dY,dc,List.cons_append,ch] at h;cases x<;>simp at h
  | succ e=>simp only[dc,List.cons_append,ch] at h;obtain⟨hr,C⟩:=D h.2;exact⟨af Nat.succ hr,C⟩
lemma gx:∀(A D:List Bool) (B i e C:List ℕ),B.length=I A->e.length=F A->(∀r∈B,1<=r)->(∀s∈e,1<=s)->i.length=I D->C.length=F D->(∀r∈i,1<=r)->(∀s∈C,1<=s)->cJ A B e=cJ D i C->A=D/\B=i/\e=C
 | [],[],[],[],[],[],_,_,_,_,_,_,_,_,_=>⟨rfl,rfl,rfl⟩
 | [],false::_,[],r::_,[],_,_,_,_,_,_,_,H,_,h=>by
  have:=H r dO;cases r with
  | zero=>omega
  | succ r=>simp[cJ,dc] at h
 | [],true::_,[],_,[],s::_,_,_,_,_,_,_,_,hs2,h=>by
  have:=hs2 s dO;cases s with
  | zero=>omega
  | succ s=>simp[cJ,dc] at h
 | false::_,[],r::_,[],_,[],_,_,G,_,_,_,_,_,h=>by
  have:=G r dO;cases r with
  | zero=>omega
  | succ r=>simp[cJ,dc] at h
 | true::_,[],_,[],s::_,[],_,_,_,hs1,_,_,_,_,h=>by
  have:=hs1 s dO;cases s with
  | zero=>omega
  | succ s=>simp[cJ,dc] at h
 | false::A,true::D,L::B,i,e,s₂::C,_,_,G,_,_,_,_,hs2,h=>by
  have h1:=G L dO;have h2:=hs2 s₂ dO
  cases L with
  | zero=>omega
  | succ L=>cases s₂ with
   | zero=>omega
   | succ s₂=>simp[cJ,dc] at h
 | true::A,false::D,B,N::i,s₁::e,C,_,_,_,hs1,_,_,H,_,h=>by
  have h1:=hs1 s₁ dO;have h2:=H N dO
  cases s₁ with
  | zero=>omega
  | succ s₁=>cases N with
   | zero=>omega
   | succ N=>simp[cJ,dc] at h
 | false::A,false::D,L::B,N::i,e,C,
  hrl1,hsl1,G,hs1,hrl2,hsl2,H,hs2,h=>by
  simp only[cJ] at h
  obtain⟨rfl,Q⟩:=iq (x:=false) h
  obtain⟨rfl,rfl,rfl⟩:=gx A D B i e C (by simpa using hrl1) (by simpa using hsl1) (fun x T=>G x (List.mem_cons_of_mem _ T)) hs1 (by simpa using hrl2) (by simpa using hsl2) (fun x T=>H x (List.mem_cons_of_mem _ T)) hs2 Q
  exact⟨rfl,rfl,rfl⟩
 | true::A,true::D,B,i,s₁::e,s₂::C,
  hrl1,hsl1,G,hs1,hrl2,hsl2,H,hs2,h=>by
  simp only[cJ] at h
  obtain⟨rfl,Q⟩:=iq (x:=true) h
  obtain⟨rfl,rfl,rfl⟩:=gx A D B i e C (by simpa using hrl1) (by simpa using hsl1) G (fun x T=>hs1 x (List.mem_cons_of_mem _ T)) (by simpa using hrl2) (by simpa using hsl2) H (fun x T=>hs2 x (List.mem_cons_of_mem _ T)) Q
  exact⟨rfl,rfl,rfl⟩
 | [],_,_::_,_,_,_,E,_,_,_,_,_,_,_,_=>by simp at E
 | [],_,_,_,_::_,_,_,K,_,_,_,_,_,_,_=>by simp at K
 | _,[],_,_::_,_,_,_,_,_,_,E,_,_,_,_=>by simp at E
 | _,[],_,_,_,_::_,_,_,_,_,_,K,_,_,_=>by simp at K
 | false::_,_,[],_,_,_,E,_,_,_,_,_,_,_,_=>by simp at E
 | true::_,_,_,_,[],_,_,K,_,_,_,_,_,_,_=>by simp at K
 | _,false::_,_,[],_,_,_,_,_,_,E,_,_,_,_=>by simp at E
 | _,true::_,_,_,_,[],_,_,_,_,_,K,_,_,_=>by simp at K
def eM (n u RA RB:ℕ):bf (List Bool):=(((da n).filter (fun bs=>I bs=u))×ˢ(dG RA u×ˢdG RB (n-u))).image fun p=>cJ p.1 p.2.1 p.2.2
lemma fL:∀(n u:ℕ),((da n).filter (fun e=>I e=u)).card=choose n u
 | 0,0=>by decide
 | 0,_+1=>by simp[da]
 | n+1,0=>by
  have i:(da (n+1)).filter (fun e=>I e=0)=((da n).filter (fun e=>I e=0)).image (List.cons true):=by
   ext w;simp only[bD,eK,bc];cases w with
   | nil=>simp
   | cons b B=>cases b<;>simp
  rw[i,cM _ (fun _ _ h=>(List.cons.inj h).2),fL n 0];simp
 | n+1,u+1=>by
  have i:(da (n+1)).filter (fun e=>I e=u+1)=((da n).filter (fun e=>I e=u)).image (List.cons false)∪ ((da n).filter (fun e=>I e=u+1)).image (List.cons true):=by
   ext w;simp only[bD,eK,bi,bc];cases w with
   | nil=>simp
   | cons b B=>cases b<;>simp
  have A:Disjoint (((da n).filter (fun e=>I e=u)).image (List.cons false)) (((da n).filter (fun e=>I e=u+1)).image (List.cons true)):=dg.mpr fun w h1 h2=>by
    obtain⟨_,_,rfl⟩:=an h1;obtain⟨_,_,h⟩:=an h2;simp at h
  rw[i,card_union_of_disjoint A,cM _ (fun _ _ h=>(List.cons.inj h).2),cM _ (fun _ _ h=>(List.cons.inj h).2),fL n u,fL n (u+1),Nat.choose_succ_succ]
lemma ir {n u B C:ℕ} {w:List Bool} (K:w∈eM n u B C) :I w=B+(n-u)/\F w=u+C/\S w=n:=by
 simp only[eM,bc,mem_product,bD] at K;obtain⟨⟨e,Q,N⟩,⟨⟨hlen,H⟩,A,i⟩,rfl⟩:=K;dsimp only at hlen H A i ⊢;have hlen':e.length=n:=eK.mp hlen;have T:F e=n-u:=by have:=bS e;omega
 obtain⟨U,D,G⟩:=en u B A;obtain⟨V,E,hs1⟩:=en (n-u) C i;have L:=gw e Q N (by omega) (by omega) G hs1;dsimp only at L;exact⟨by omega,by omega,by omega⟩
lemma it {n u A B:ℕ} (hu1:1<=u) (hu2:u < n) (Q:u<=A) (U:n-u<=B) :(eM n u A B).card=choose n u*choose (A-1) (u-1)*choose (B-1) (n-u-1):=by
 unfold eM;rw[card_image_of_injOn]
 . rw[card_product,card_product,fL,
    gv u A hu1 Q,gv (n-u) B (by omega) U,mul_assoc]
 . intro K h1 L h2 H;rcases K with ⟨e,E,C⟩;rcases L with ⟨i,D,G⟩;simp only[mem_coe,mem_product,bD] at h1 h2;dsimp only at h1 h2 H;have V:=eK.mp h1.1.1;have X:=eK.mp h2.1.1;have Y:F e=n-u:=(by have:=bS e;omega);have Z:F i=n-u:=(by have:=bS i;omega);obtain⟨hrl1,_,N⟩:=en u A h1.2.1;obtain⟨hsl1,_,hs1⟩:=en (n-u) B h1.2.2;obtain⟨hrl2,_,T⟩:=en u A h2.2.1;obtain⟨hsl2,_,hs2⟩:=en (n-u) B h2.2.2;obtain⟨hb,hr,hs⟩:=gx e i E D C G (by omega) (by omega) N hs1 (by omega) (by omega) T hs2 H;exact al hb (al hr hs)
lemma eu {n k:ℕ} (T U:Tri n) :(assoc n).dist (az k T) (az k U)=(assoc n).dist T U:=by
 by_cases e:n=0
 . subst e;have h1:az k T=T:=aV fun d i=>(Fin.elim0 d.1);have h2:az k U=U:=aV fun d i=>(Fin.elim0 d.1);rw[h1,h2]
 . simpa[dZ,e] using f4 (k:=k) T U
lemma iu {n:ℕ} (C:3<=n) (R T:Tri n) :(T.1 \ R.1).card<=(assoc n).dist R T:=by
 have e:∀{A B:Tri n} (w:(assoc n).Walk A B),(B.1 \ A.1).card<=w.length:=by
  intro A B w;induction w with
  | nil=>simp
  | @cons X Y Z hadj w H=>
   have i:Z.1 \ X.1⊆(Z.1 \ Y.1)∪(Y.1 \ X.1):=by
    intro d D;simp only[mem_sdiff,bi] at D ⊢;by_cases E:d∈Y.1
    . exact ac ⟨E,D.2⟩
    . exact ab ⟨D.1,E⟩
   have h1:(Y.1 \ X.1).card=1:=(by rw[fU C];exact (dw C).mp hadj);have K:=(card_le_card i).trans (card_union_le _ _);simp only[dm];omega
 obtain⟨w,G⟩:=(ci C R T).exists_walk_length_eq_dist;rw[←G];exact e w
lemma iv {n:ℕ} (e:3<=n) {R T:Tri n} (A:R≠T) :∃T':Tri n,(assoc n).Adj T T'/\(assoc n).dist R T=(assoc n).dist R T'+1:=by
 obtain⟨w,B⟩:=(ci e T R).exists_walk_length_eq_dist;cases w with
 | nil=>exact be rfl A
 | @cons _ T' _ hadj i=>
  refine⟨T',hadj,?_⟩
  have C:(assoc n).dist T' R<=i.length:=(assoc n).dist_le i;obtain⟨p,E⟩:=(ci e T' R).exists_walk_length_eq_dist;have D:(assoc n).dist T R<=(assoc n).dist T' R+1:=by
   have:=(assoc n).dist_le (dB hadj p)
   simp only[dm,E] at this;exact this
  simp only[dm] at B;rw[SimpleGraph.dist_comm (u:=R) (v:=T),SimpleGraph.dist_comm (u:=R) (v:=T')];omega
lemma dH {n:ℕ} (H:3<=n) {T U:Tri n} {d:aK n} (A:d∈T.1) (E:d∉U.1) (i:∀e∈T.1,e≠d->e∈U.1) :(assoc n).Adj T U:=by
 rw[dw H];have G:T.1 \ U.1={d}:=by
  ext e;simp only[mem_sdiff,bo];constructor
  . rintro⟨D,C⟩;by_contra B;exact C (i e D B)
  . rintro rfl;exact⟨A,E⟩
 rw[G,card_singleton]
lemma ea {n:ℕ} (i:3<=n) {R T T':Tri n} (hadj:(assoc n).Adj T T') :(assoc n).dist R T<=(assoc n).dist R T'+1:=by obtain⟨p,A⟩:=(ci i T' R).exists_walk_length_eq_dist;have e:=(assoc n).dist_le (dB hadj p);rw[SimpleGraph.dist_comm (u:=R) (v:=T),SimpleGraph.dist_comm (u:=R) (v:=T')];simp only[dm,A] at e;exact e
lemma eb {n:ℕ} (A:n=3) (T U:Tri n):(assoc n).dist T U=0:=by
 subst A;have e:T=U:=by apply aV;intro d i;have B:=cV (by omega) T;have he:T.1=∅:=dh.mp (by omega);rw[he] at i;exact be i (bE _)
 rw[e,SimpleGraph.dist_self]
lemma fM {n:ℕ} {T U:Tri n} {d d':aK n} (h1:T.1 \ U.1={d}) (h2:U.1 \ T.1={d'}) :U.1=insert d' (T.1.erase d):=by
 ext e;simp only[aQ,cr];constructor
 . intro i;by_cases A:e∈T.1
   . right;refine⟨?_,A⟩;intro B;subst B;have:e∈T.1 \ U.1:=(by rw[h1];exact ct _);exact (cq this).2 i
   . left;have:e∈U.1 \ T.1:=dl ⟨i,A⟩;rw[h2,bo] at this;exact this
 . rintro (B|⟨C,A⟩)
   . rw[B];exact (cq (h2▸ct d')).1
   . by_contra i;have:e∈T.1 \ U.1:=dl ⟨A,i⟩;rw[h1,bo] at this;exact C this
def cK {n:ℕ} (T:Tri n) (eOld:aK n) (u v:Fin n):Prop:=(u.val+1=v.val\/(u.val=0/\v.val+1=n))\/((u,v)∈T.1/\(u,v)≠eOld)
lemma dV {n:ℕ} {u v:Fin n} {d':aK n} (h:(u.val < d'.1.val/\d'.1.val < v.val/\v.val < d'.2.val)\/(d'.1.val < u.val/\u.val < d'.2.val/\d'.2.val < v.val)) :Crosses (u,v) d':=by
 rcases h with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
 . exact ab ⟨au.mpr h1,au.mpr h2,au.mpr h3⟩
 . exact ac ⟨au.mpr h1,au.mpr h2,au.mpr h3⟩
lemma ev {n:ℕ} {T U:Tri n} {a b c d:Fin n} (a5:a.val < b.val) (a6:b.val < c.val) (a7:c.val < d.val) (hs1:cK T (a,c) a b) (hs2:cK T (a,c) b c) (hs3:cK T (a,c) c d) (E:cK T (a,c) a d) {d':aK n} (X:T.1 \ U.1={(a,c)}) (Y:U.1 \ T.1={d'}) (G:Crosses (a,c) d'):d'=(b,d):=by
 have D:d'∈U.1:=(cq (Y▸ct d')).1;have L:∀e∈T.1,e≠(a,c)->¬Crosses e d':=fun e K i=>by
  have V:e∈U.1:=by by_contra Q;have:e∈T.1 \ U.1:=dl ⟨K,Q⟩;rw[X,bo] at this;exact i this
  exact U.2.2.1 e V d' D
 have hmem:∀u v,cK T (a,c) u v->u.val+2<=v.val->¬(u.val=0/\v.val+1=n)->¬Crosses (u,v) d':=fun u v Z h2 h0=>by
  rcases Z with (h1|h0')|⟨hmem,i⟩
  . omega
  . exact be h0' h0
  . exact L (u,v) hmem i
 have ha:=a.isLt;have hb:=b.isLt;have hc:=c.isLt;have hd:=d.isLt;have a4:d'.1.val < d'.2.val:=b8 (U.2.1 d' D);rcases G with ⟨A,B,C⟩|⟨A,B,C⟩
 . simp only[au] at A B C;have H:d'.1.val=b.val:=by
    by_contra i;rcases lt_or_gt_of_ne i with hlt|hgt
    . exact hmem a b hs1 (by omega) (by omega) (dV (ab ⟨A,hlt,by omega⟩))
    . exact hmem b c hs2 (by omega) (by omega) (dV (ab ⟨hgt,B,C⟩))
   have N:d'.2.val=d.val:=by
    by_contra i;rcases lt_or_gt_of_ne i with hlt|hgt
    . exact hmem c d hs3 (by omega) (by omega) (dV (ac ⟨by omega,C,hlt⟩))
    . exact hmem a d E (by omega) (by omega) (dV (ab ⟨A,by omega,hgt⟩))
   exact al (ad H) (ad N)
 . simp only[au] at A B C;exfalso;exact hmem a d E (by omega) (by omega) (dV (ac ⟨A,B,by omega⟩))
lemma ec {n:ℕ} {T U:Tri n} {a b c d:Fin n} (a4:a.val < b.val) (a5:b.val < c.val) (a6:c.val < d.val) (hs1:cK T (b,d) a b) (hs2:cK T (b,d) b c) (hs3:cK T (b,d) c d) (D:cK T (b,d) a d) {d':aK n} (X:T.1 \ U.1={(b,d)}) (Y:U.1 \ T.1={d'}) (G:Crosses (b,d) d'):d'=(a,c):=by
 have E:d'∈U.1:=(cq (Y▸ct d')).1;have L:∀e∈T.1,e≠(b,d)->¬Crosses e d':=fun e K i=>by
  have V:e∈U.1:=by by_contra Q;have:e∈T.1 \ U.1:=dl ⟨K,Q⟩;rw[X,bo] at this;exact i this
  exact U.2.2.1 e V d' E
 have hmem:∀u v,cK T (b,d) u v->u.val+2<=v.val->¬(u.val=0/\v.val+1=n)->¬Crosses (u,v) d':=fun u v Z h2 h0=>by
  rcases Z with (h1|h0')|⟨hmem,i⟩
  . omega
  . exact be h0' h0
  . exact L (u,v) hmem i
 have ha:=a.isLt;have hb:=b.isLt;have hc:=c.isLt;have hd:=d.isLt;rcases G with ⟨C,A,B⟩|⟨C,A,B⟩
 . simp only[au] at C A B;exfalso;exact hmem a d D (by omega) (by omega) (dV (ab ⟨by omega,A,B⟩))
 . simp only[au] at C A B;have H:d'.1.val=a.val:=by
    by_contra i;rcases lt_or_gt_of_ne i with hlt|hgt
    . exact hmem a d D (by omega) (by omega) (dV (ac ⟨hlt,by omega,B⟩))
    . exact hmem a b hs1 (by omega) (by omega) (dV (ab ⟨hgt,C,A⟩))
   have N:d'.2.val=c.val:=by
    by_contra i;rcases lt_or_gt_of_ne i with hlt|hgt
    . exact hmem b c hs2 (by omega) (by omega) (dV (ac ⟨by omega,A,hlt⟩))
    . exact hmem c d hs3 (by omega) (by omega) (dV (ac ⟨by omega,hgt,B⟩))
   exact al (ad H) (ad N)
lemma iw {n:ℕ} (hn:3<=n) (R U:Tri (n+1)) (X:(⟨0,by omega⟩,⟨n-1,by omega⟩)∈U.1) (C:Fin (n+1)×Fin (n+1)) (hdR:C∈R.1) (Q:∀d∈R.1,(d.1.val=n\/d.2.val=n)↔d=C) :(assoc (n+1)).dist R U=(assoc n).dist (aN n ⟨n-1,by omega⟩ R) (aN n ⟨n-1,by omega⟩ U)+1:=by
 let Z:=az 2 R;let U2:=az 2 U;have H:∀x:Fin (n+1),(ak 2 x).val=1↔x.val=n:=by
  intro x;have hx:=x.isLt;simp only[ak];by_cases hlt:x.val+2 < n+1
  . rw[aW hlt];omega
  . rcases (show x.val=n-1\/x.val=n by omega) with h|h
    . rw[h,show n-1+2=n+1 by omega];simp;omega
    . rw[h,show n+2=(n+1)+1 by omega,di,aW (by omega)];simp
 have Y:(⟨0,by omega⟩,⟨2,by omega⟩)∈U2.1:=by
  refine aL ⟨(⟨0,by omega⟩,⟨n-1,by omega⟩),X,?_⟩
  unfold aA bu ak;have h1:(0+2)%(n+1)=2:=aW (by omega);have h2:(n-1+2)%(n+1)=0:=by rw[show n-1+2=n+1 by omega];simp
  have b3:¬((⟨(0+2)%(n+1),by omega⟩:Fin (n+1))<=⟨(n-1+2)%(n+1),by omega⟩):=by simp[h1,h2]
  rw[aj b3];ext<;>simp[h1,h2]
 have a6:aA 2 C∈Z.1:=aL ⟨C,hdR,rfl⟩;have G:∀d∈Z.1,(d.1.val=1\/d.2.val=1)↔d=aA 2 C:=by
  intro d hd;obtain⟨e,a4,rfl⟩:=an hd;have K:((aA 2 e).1.val=1\/(aA 2 e).2.val=1)↔(e.1.val=n\/e.2.val=n):=by
   unfold aA bu;split_ifs
   . simp only[H]
   . simp only[H];exact or_comm
  rw[K,Q e a4];constructor
  . intro h;rw[h]
  . intro h;have D:=af (aA (n-1)) h;rw[dx,dx,show 2+(n-1)=n+1 by omega,fX (le_of_lt (b8 (R.2.1 e a4))),fX (le_of_lt (b8 (R.2.1 C hdR)))] at D
    exact D
 have E:=(ei hn ⟨0,by omega⟩ (by simp;omega) Z U2 Y (aA 2 C) a6 G (ci hn _ _)).2
 have i:∀T:Tri (n+1),az (n-1) (aN n ⟨0,by omega⟩ (az 2 T))=aN n ⟨n-1,by omega⟩ T:=by
  intro T;apply aV;intro d hd;obtain⟨e,he,rfl⟩:=an hd;obtain⟨a7,N⟩:=ar he;obtain⟨f,hf,rfl⟩:=an a7;obtain⟨g,a5,rfl⟩:=an hf;have B:=T.2.1 g a5;have b6:=B.1;have b5:=g.2.isLt;have L:aA (n-1) (J (aO n ⟨0,by omega⟩) (aA 2 g))=J (aO n ⟨n-1,by omega⟩) g:=by
   have hv:∀x:Fin (n+1),ak (n-1) (aO n ⟨0,by omega⟩ (ak 2 x))=aO n ⟨n-1,by omega⟩ x:=by
    intro x;have hx:=x.isLt;ext;simp only[ak,aR];by_cases b0:x.val+2 < n+1
    . rw[aW b0,aj (by omega),ao (by omega)];rw[show x.val+2-1+(n-1)=n+x.val by omega,di]
      exact aW (by omega)
    . rcases (show x.val=n-1\/x.val=n by omega) with h|h
      . rw[h,show n-1+2=n+1 by omega,Nat.mod_self,ao (by omega),ao (by omega)]
        simp[aW (show n-1 < n by omega)]
      . rw[h,show n+2=(n+1)+1 by omega,di,
         aW (show 1 < n+1 by omega),
         aj (by omega),aj (by omega)]
        simp[aW (show n-1 < n by omega)]
   unfold aA bu J;have h12:aO n ⟨n-1,by omega⟩ g.1<=aO n ⟨n-1,by omega⟩ g.2:=dv n ⟨n-1,by omega⟩ (le_of_lt (b8 B))
   split_ifs with b7 A A
   . rw[hv,hv]
   . rw[hv,hv] at A ⊢;exact be h12 A
   . exfalso;rw[hv,hv] at A;have b4:aO n ⟨n-1,by omega⟩ g.2=aO n ⟨n-1,by omega⟩ g.1:=cZ A h12
     have V:=af Fin.val b4;simp only[aR] at V;split_ifs at V<;>omega
   . rw[hv,hv]
  rw[L];refine bd ⟨aL ⟨g,a5,rfl⟩,?_⟩;rw[←L];exact eV (n-1) N
 have h1:=eu (k:=2) R U;have h2:=eu (k:=n-1) (aN n ⟨0,by omega⟩ (az 2 R)) (aN n ⟨0,by omega⟩ (az 2 U))
 rw[i,i] at h2;dsimp only[Z,U2] at E;rw[←h1,E,←h2]
def cL {n:ℕ} (i:Fin n):Fin n:=⟨n-1-i.val,by omega⟩
lemma ix {n:ℕ} (e:1<=n) (i:Fin n) :ak (n-1) (cW i)=cL i:=by
 have hi:=i.isLt;ext;simp only[ak,eE,cL];by_cases h0:i.val=0
 . rw[ao h0];simp[h0,aW (show n-1 < n by omega)]
 . rw[aj h0,show n-i.val+(n-1)=n+(n-1-i.val) by omega,di]
   exact aW (by omega)
def db {n:ℕ} (T:Tri n):Tri n:=az (n-1) (bn T)
lemma gy {n:ℕ} (T U:Tri n) :(assoc n).dist (db T) (db U)=(assoc n).dist T U:=by unfold db;rw[eu,ft]
lemma iy {n:ℕ} (H:3<=n) (T:Tri n) (d:aK n) :d∈(db T).1↔(cL d.2,cL d.1)∈T.1:=by
 have i:∀x:Fin n,cL (cL x)=x:=fun x=>by
  ext;simp[cL];omega
 have B:∀e:aK n,e.1<=e.2->aA (n-1) (bH e)=(cL e.2,cL e.1):=fun e he=>by
  have h1:=ix (by omega) e.1;have h2:=ix (by omega) e.2;unfold aA bH bu;have A:cL e.2<=cL e.1:=by simp[bb,cL];omega
  split_ifs with K E G
  . rw[h1,h2] at E ⊢;exact al (cZ A E).symm (cZ A E)
  . rw[h1,h2]
  . rw[h1,h2]
  . rw[h1,h2] at G;exact be A G
 constructor
 . intro C;obtain⟨e,he,rfl⟩:=an C;obtain⟨f,D,rfl⟩:=an he;rw[B f (le_of_lt (b8 (T.2.1 f D))),i,i];exact D
 . intro C;have A:cL d.2<=cL d.1:=le_of_lt (b8 (T.2.1 _ C));refine aL ⟨bH (cL d.2,cL d.1),aL ⟨_,C,rfl⟩,?_⟩;rw[B _ A,i,i]
lemma a8 (x y:ℕ):∀(w:List Bool),F w<=y->∀p:ℕ×ℕ,p∈ap x y w↔∃u v:List Bool,w=u++v/\p=(x+I u,y-F u)
 | [],_,p=>by
  simp only[ap,bo]
  constructor
  . rintro rfl;exact⟨[],[],rfl,by simp⟩
  . rintro⟨u,v,h,rfl⟩;have hu:u=[]:=by cases u with | nil=>rfl | cons _ _=>simp at h
    subst hu;simp
 | false::w,e,p=>by
  simp only[ap,aQ,bW] at e ⊢;rw[a8 (x+1) y w e p];constructor
  . rintro (rfl|⟨u,v,rfl,rfl⟩)
    . exact⟨[],false::w,rfl,by simp⟩
    . exact⟨false::u,v,rfl,by simp;omega⟩
  . rintro⟨u,v,h,rfl⟩;cases u with
    | nil=>left;simp
    | cons a u=>simp only[List.cons_append,ch] at h;obtain⟨rfl,rfl⟩:=h;right;exact⟨u,v,rfl,by simp;omega⟩
 | true::w,e,p=>by
  simp only[ap,aQ,bP] at e ⊢;rw[a8 x (y-1) w (by omega) p];constructor
  . rintro (rfl|⟨u,v,rfl,rfl⟩)
    . exact⟨[],true::w,rfl,by simp⟩
    . exact⟨true::u,v,rfl,by simp;omega⟩
  . rintro⟨u,v,h,rfl⟩;cases u with
    | nil=>left;simp
    | cons a u=>simp only[List.cons_append,ch] at h;obtain⟨rfl,rfl⟩:=h;right;exact⟨u,v,rfl,by simp;omega⟩
lemma cc:∀w:List Bool,I (w.map (!·))=F w
 | []=>rfl
 | false::w=>by simp[cc w]
 | true::w=>by simp[cc w]
lemma b9:∀w:List Bool,F (w.map (!·))=I w
 | []=>rfl
 | false::w=>by simp[b9 w]
 | true::w=>by simp[b9 w]
lemma dk (w:List Bool):I w.reverse=I w:=by simp[I,List.count_reverse]
lemma dA (w:List Bool):F w.reverse=F w:=by simp[F,List.count_reverse]
lemma iz (w:List Bool):P (w.reverse.map (!·))=P w:=by
 have i:∀u:List Bool,P (u.reverse.map (!·))<=P u:=fun u=>by
  obtain⟨s,t,B,C⟩:=d9 u;have e:u.reverse.map (!·)=(t.reverse.map (!·))++(s.reverse.map (!·)):=by rw[←B,List.reverse_append,List.map_append]
  rw[←C,e]
  calc P ((t.reverse.map (!·))++(s.reverse.map (!·)))
    <=F (t.reverse.map (!·))+I (s.reverse.map (!·)):=de _ _
    _=F s+I t:=by rw[b9,cc,dk,dA];omega
 apply cZ (i w);have A:(w.reverse.map (!·)).reverse.map (!·)=w:=by rw[←List.map_reverse,List.reverse_reverse,List.map_map];simp[Function.comp_def]
 have:=i (w.reverse.map (!·))
 rwa[A] at this
def fe (p q:ℕ) (d:Fin (p+q+4)×Fin (p+q+4)):Prop:=IsDiag (p+q+4) d/\((d.1.val=0/\d.2.val<=p+2)\/d.1.val=p+2)
instance decidableIsOppRootDiag (p q:ℕ) (d:Fin (p+q+4)×Fin (p+q+4)) :Decidable (fe p q d):=by unfold fe;infer_instance
def aI (p q:ℕ):Tri (p+q+4):=dd (by omega) (univ.filter (fe p q)) (fun d hd=>(ar hd).2.1) (fun d₁ h₁ d₂ h₂ hcr=>by
   have p₁:=(ar h₁).2;have p₂:=(ar h₂).2
   rcases hcr with ⟨c1,c2,c3⟩|⟨c1,c2,c3⟩<;>simp only[au] at c1 c2 c3<;>
   rcases p₁.2 with ⟨a1,b1⟩|a1<;>rcases p₂.2 with ⟨a2,b2⟩|a2<;>omega)
  (by
      let S1:=(Icc 2 (p+2)).attach.image fun j=>
       ((⟨0,by omega⟩:Fin (p+q+4)),(⟨j.1,by have:=(mem_Icc.mp j.2).2;omega⟩:Fin (p+q+4)))
      let S2:=(Icc (p+4) (p+q+3)).attach.image fun j=>
       ((⟨p+2,by omega⟩:Fin (p+q+4)),(⟨j.1,by have:=(mem_Icc.mp j.2).2;omega⟩:Fin (p+q+4)))
      have heq:univ.filter (fe p q)=S1∪S2:=by
       ext d;simp only[bD,bp,true_and,bi,bc,mem_attach,Subtype.exists,mem_Icc,S1,S2];constructor
       . rintro⟨hd,⟨h1,h2⟩|h1⟩
         . left;refine⟨d.2.val,⟨by have:=hd.1;omega,h2⟩,al (ad h1.symm) rfl⟩
         . right;refine⟨d.2.val,⟨by have:=hd.1;omega,by have:=d.2.isLt;omega⟩,al (ad h1.symm) rfl⟩
       . rintro (⟨j,⟨h1,h2⟩,rfl⟩|⟨j,⟨h1,h2⟩,rfl⟩)
         . exact⟨⟨by dsimp;omega,by dsimp;omega⟩,ab ⟨rfl,h2⟩⟩
         . exact⟨⟨by dsimp;omega,by dsimp;omega⟩,ac rfl⟩
      have e:Disjoint S1 S2:=dg.mpr fun d h1 h2=>by
       obtain⟨_,_,rfl⟩:=an h1;obtain⟨_,_,h⟩:=an h2
       have:=aB h;dsimp at this;omega
      rw[heq,card_union_of_disjoint e,cM _ (fun a b h=>cN (aC h)),cM _ (fun a b h=>cN (aC h)),card_attach,card_attach,Nat.card_Icc,Nat.card_Icc];omega)
lemma bQ (p q:ℕ) (d:Fin (p+q+4)×Fin (p+q+4)) :d∈(aI p q).1↔fe p q d:=by simp[aI,dd]
def aY (W:List Bool):Tri (I W+F W+4):=
 let L:=ap 1 (I W+F W+3) W
 let hb:∀p∈L,1<=p.1/\p.1<=I W+1/\I W+3<=p.2/\p.2<=I W+F W+3:=fun p hp=>by
  have:=aD (by omega) hp;omega
 dd (by omega) (L.attach.image fun p=>(⟨p.1.1,by have:=hb p.1 p.2;omega⟩,⟨p.1.2,by have:=hb p.1 p.2;omega⟩)) (fun d hd=>by
   obtain⟨p,_,rfl⟩:=an hd;have:=hb p.1 p.2;exact⟨by dsimp;omega,by dsimp;omega⟩)
  (fun d₁ h₁ d₂ h₂=>by
   obtain⟨p,_,rfl⟩:=an h₁;obtain⟨q,_,rfl⟩:=an h₂
   have hm:=em 1 (I W+F W+3) W (by omega) p.1 p.2 q.1 q.2
   rintro (⟨c1,c2,c3⟩|⟨c1,c2,c3⟩)<;>simp only[au] at c1 c2 c3<;>omega)
  (by
      rw[cM _ (fun a b h=>cN (al (aB h) (aC h))),card_attach,dN 1 (I W+F W+3) W (by omega)]
      have:=bS W;omega)
lemma bX (W:List Bool) (d:Fin (I W+F W+4)×Fin (I W+F W+4)) :d∈(aY W).1↔(d.1.val,d.2.val)∈ap 1 (I W+F W+3) W:=by
 simp only[aY,dd,bc,mem_attach,true_and,Subtype.exists];constructor
 . rintro⟨p,e,rfl⟩;exact e
 . intro e;exact⟨(d.1.val,d.2.val),e,al (ad rfl) (ad rfl)⟩
lemma iA (W:List Bool) :
 let W':=W.reverse.map (!·)
 let B:I W+F W+4=I W'+F W'+4:=by dsimp only[W'];rw[cc,b9,dk,dA];omega
 O B (az (F W+2) (aI (I W) (F W)))=aI (I W') (F W')/\
 O B (az (F W+2) (aY W))=aY W':=by
 intro W' B;have hF':I W'=F W:=by dsimp only[W'];rw[cc,dA]
 have hT':F W'=I W:=by dsimp only[W'];rw[b9,dk]
 constructor
 . apply aV;intro d D;have H:=D;rw[aq] at D;obtain⟨e,he,C⟩:=an D;rw[bQ] at he ⊢;refine⟨(O B (az (F W+2) (aI (I W) (F W)))).2.1 d H,?_⟩;have hd1:d.1.val=(aA (F W+2) e).1.val:=(by have:=aB C;simpa only[cR] using this.symm);have G:d.2.val=(aA (F W+2) e).2.val:=(by have:=aC C;simpa only[cR] using this.symm);have he1:=e.1.isLt;have he2:=e.2.isLt;have U:=he.1.1;rw[hd1,G,hF'];unfold aA bu ak;rcases he.2 with ⟨ha,hb⟩|ha
   . have i:(e.1.val+(F W+2))%(I W+F W+4)=F W+2:=by
      rw[ha,zero_add];exact aW (by omega)
     by_cases T:e.2.val=I W+2
     . have A:(e.2.val+(F W+2))%(I W+F W+4)=0:=by
        rw[T,show I W+2+(F W+2)=I W+F W+4 by omega];simp
       split_ifs with N
       . exfalso;simp only[bb,i,A] at N;omega
       . left;exact⟨by simp only[A],by simp only[i];omega⟩
     . have A:(e.2.val+(F W+2))%(I W+F W+4)=e.2.val+F W+2:=aW (by omega);split_ifs with N
       . right;simp only[i]
       . exfalso;simp only[bb,i,A] at N;omega
   . have i:(e.1.val+(F W+2))%(I W+F W+4)=0:=by
      rw[ha,show I W+2+(F W+2)=I W+F W+4 by omega];simp
     have A:(e.2.val+(F W+2))%(I W+F W+4)=e.2.val-(I W+2):=by
      rw[show e.2.val+(F W+2)=(I W+F W+4)+(e.2.val-(I W+2)) by omega,di]
      exact aW (by omega)
     split_ifs with N
     . left;exact⟨by simp only[i],by simp only[A];omega⟩
     . exfalso;simp only[bb,i,A] at N;omega
 . apply aV;intro d D;rw[aq] at D;obtain⟨e,he,C⟩:=an D;rw[bX] at he ⊢;obtain⟨u,v,L,Q⟩:=(a8 1 _ W (by omega) _).mp he;have hd1:d.1.val=(aA (F W+2) e).1.val:=(by have:=aB C;simpa only[cR] using this.symm);have G:d.2.val=(aA (F W+2) e).2.val:=(by have:=aC C;simpa only[cR] using this.symm);have he1:e.1.val=1+I u:=af Prod.fst Q;have he2:e.2.val=I W+F W+3-F u:=af Prod.snd Q;have V:I W=I u+I v:=(by rw[L,aX]);have X:F W=F u+F v:=(by rw[L,aT]);have i:(e.1.val+(F W+2))%(I W+F W+4)=1+I u+F W+2:=by
    have:e.1.val+(F W+2) < I W+F W+4:=(by omega);rw[aW this];omega
   have A:(e.2.val+(F W+2))%(I W+F W+4)=1+F v:=(by have:e.2.val+(F W+2)=(I W+F W+4)+(1+F v):=(by omega);rw[this,di];exact aW (by omega));rw[a8 1 _ W' (by omega)];refine⟨v.reverse.map (!·),u.reverse.map (!·),by dsimp only[W'];rw[L,List.reverse_append,List.map_append],?_⟩
   rw[hd1,G,hF',hT',cc,b9,dk,dA];have K:(ak (F W+2) e.1).val=1+I u+F W+2:=i;have E:(ak (F W+2) e.2).val=1+F v:=A;have hlt:¬ak (F W+2) e.1<=ak (F W+2) e.2:=(by simp only[bb,K,E];omega);unfold aA bu;rw[aj hlt];exact al (by dsimp only;exact E) (by dsimp only;rw[K];omega)
lemma iB (W':List Bool) :
 let W:=false::W'
 let E:(I W+F W+4)-(2-0)+1=I W'+F W'+4:=by simp[W];omega
 O E (aG (⟨0,by omega⟩:Fin (I W+F W+4)) ⟨2,by omega⟩ (by simp) (aI (I W) (F W)))=aI (I W') (F W'):=by
 intro W E;apply aV;intro d G;have B:=G;rw[aq] at G;obtain⟨H,A⟩:=ar G;obtain⟨e,he,D⟩:=an H;rw[bQ] at he ⊢;refine⟨(O E _).2.1 d B,?_⟩;have h1:d.1.val=(bA (⟨0,by omega⟩:Fin (I W+F W+4)) ⟨2,by omega⟩ (by simp) e.1).val:=by have:=aB D;simpa only[cR,J] using this.symm
 have h2:d.2.val=(bA (⟨0,by omega⟩:Fin (I W+F W+4)) ⟨2,by omega⟩ (by simp) e.2).val:=by have:=aC D;simpa only[cR,J] using this.symm
 have K:=he.1.1;have hd1:=A.1;have L:I W=I W'+1:=by simp[W]
 have i:d.1.val=(if e.1.val<=0 then e.1.val else if e.1.val < 2 then 0 else e.1.val-1):=by rw[h1,bm];simp
 have C:d.2.val=(if e.2.val<=0 then e.2.val else if e.2.val < 2 then 0 else e.2.val-1):=by rw[h2,bm];simp
 rcases he.2 with ⟨ha,hb⟩|ha
 . left;exact⟨by split_ifs at i<;>omega,by split_ifs at C<;>omega⟩
 . right;split_ifs at i<;>omega
lemma iC (p q:ℕ) :aN (p+q+4) ⟨p+q+3,by omega⟩ (O (by omega:p+(q+1)+4=(p+q+4)+1) (aI p (q+1)))=aI p q:=by
 apply aV;intro d D;obtain⟨B,i⟩:=ar D;obtain⟨e,he,A⟩:=an B;rw[aq,bQ] at he;rw[bQ];refine⟨i,?_⟩;have h1:d.1.val=(aO (p+q+4) ⟨p+q+3,by omega⟩ e.1).val:=by have:=aB A;simpa only[J] using this.symm
 have h2:d.2.val=(aO (p+q+4) ⟨p+q+3,by omega⟩ e.2).val:=by have:=aC A;simpa only[J] using this.symm
 have C:=he.1.1;have he2:=e.2.isLt;have hd1:=i.1;dsimp only at C;rw[aR] at h1 h2;dsimp only at h1 h2;rcases he.2 with ⟨ha,hb⟩|ha<;>dsimp only at ha
 . dsimp only at hb;left;exact⟨by split_ifs at h1<;>omega,by split_ifs at h2<;>omega⟩
 . right;split_ifs at h1<;>omega
lemma iD (i:List Bool) (d5:i≠[]) {d:ℕ} (ih:∀m < d,∀U:List Bool,(assoc (I U+F U+4)).dist (aI (I U) (F U)) (aY U)=m->U.length+1+P U<=m) (T':Tri (I i+F i+4)) (hadj:(assoc (I i+F i+4)).Adj (aY i) T') (e4:(assoc (I i+F i+4)).dist (aI (I i) (F i)) T'+1=d) (cs:(⟨1,by omega⟩,⟨I i+F i+3,by omega⟩)∉T'.1) :i.length+1+P i<=d:=by
 cases i with
 | nil=>exact be rfl d5
 | cons x W'=>
 let N:=I (x::W')+F (x::W')+4;let T:aK N:=(⟨1,by omega⟩,⟨N-1,by omega⟩)
 obtain⟨e,e',a5,Y,c2⟩:=eC (by omega) hadj;have bs:e=T:=by have hmem:T∈(aY (x::W')).1 \ T'.1:=dl ⟨(bX (x::W') _).mpr (cG 1 _ (x::W')),cs⟩;rw[a5,bo] at hmem;exact hmem.symm
 subst bs;have B:T'.1=insert e' ((aY (x::W')).1.erase T):=fM a5 Y;have Z:∀a b:Fin N,(a.val,b.val)∈ap 1 (N-1) (x::W')->(a,b)≠T->cK (aY (x::W')) T a b:=fun a b hm hn=>ac ⟨(bX _ _).mpr hm,hn⟩;cases x with
 | false=>
  have he':e'=(⟨0,by omega⟩,⟨2,by omega⟩):=ec (a:=⟨0,by omega⟩) (b:=⟨1,by omega⟩) (c:=⟨2,by omega⟩) (d:=⟨N-1,by omega⟩) (by simp) (by simp) (by simp[N]) (ab (ab rfl)) (ab (ab rfl)) (Z _ _ (by simp[ap,cG]) (by intro h;have:=aB h;simp[T] at this)) (ab (ac ⟨rfl,by simp[N]⟩)) a5 Y c2
  have c0:=dJ (a:=⟨0,by omega⟩) (b:=⟨2,by omega⟩) ⟨by simp,by simp⟩ (aI (I (false::W')) (F (false::W'))) T' ((bQ _ _ _).mpr ⟨⟨by simp,by simp⟩,ab ⟨rfl,by simp⟩⟩) (by rw[B,he'];exact cl _ _)
  have hN:N-(2-0)+1=I W'+F W'+4:=by simp[N];omega
  have b3:O hN (aG (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ (by simp) (aI (I (false::W')) (F (false::W'))))=aI (I W') (F W'):=iB W'
  have b4:O hN (aG (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ (by simp) T')=aY W':=by
   apply aV;intro f D;rw[aq] at D;obtain⟨V,G⟩:=ar D;obtain⟨g,b0,Q⟩:=an V;rw[B,aQ,cr] at b0;rcases b0 with hge'|⟨X,E⟩
   . exfalso;have h1:=G.1;have h2:(bA (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ (by simp) g.1).val=0:=by rw[hge',he',bm];simp
     have h3:(bA (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ (by simp) g.2).val=1:=by rw[hge',he',bm];simp
     have:=aB Q;have:=aC Q
     simp only[J] at*;omega
   . rw[bX] at E ⊢;rw[ap,aQ] at E;rcases E with h1|hrest
     . exfalso;apply X;ext;exact af Prod.fst h1;exact af Prod.snd h1
     . obtain⟨C,K,rfl,c3⟩:=(a8 2 _ W' (by omega) _).mp hrest;have f2:g.1.val=2+I C:=af Prod.fst c3;have f1:g.2.val=I (false::(C++K))+F (false::(C++K))+3-F C:=af Prod.snd c3;have d6:f.1.val=(if g.1.val<=0 then g.1.val else if g.1.val < 2 then 0 else g.1.val-1):=(by have:=aB Q;simp only[J,bm] at this;simpa using this.symm);have c1:f.2.val=(if g.2.val<=0 then g.2.val else if g.2.val < 2 then 0 else g.2.val-1):=(by have:=aC Q;simp only[J,bm] at this;simpa using this.symm);have f3:I (false::(C++K))=I (C++K)+1:=(by simp);have fc:F (false::(C++K))=F (C++K):=(by simp);have e6:I C<=I (C++K):=(by rw[aX];omega);have e5:F C<=F (C++K):=(by rw[aT];omega);rw[a8 1 _ (C++K) (by omega)];refine⟨C,K,rfl,al ?_ ?_⟩
       . dsimp only;rw[d6];split_ifs<;>omega
       . dsimp only;rw[c1];split_ifs<;>omega
  have h3:=eb rfl (bh (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ (by simp) (aI (I (false::W')) (F (false::W')))) (bh (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ (by simp) T')
  have a4:=bk hN (aG (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ (by simp) (aI (I (false::W')) (F (false::W')))) (aG (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ (by simp) T')
  rw[b3,b4] at a4;have d1:(assoc (I W'+F W'+4)).dist (aI (I W') (F W')) (aY W')=d-1:=by rw[a4];have h1:(assoc N).dist (aI (I (false::W')) (F (false::W'))) T'=d-1:=(by dsimp only[N];omega);dsimp only at c0;rw[c0,h3,zero_add] at h1;exact h1
  have hd':=ih (d-1) (by omega) W' d1;rw[bY,kp];omega
 | true=>
  have A:I (true::W')=I W':=by simp
  have L:F (true::W')=F W'+1:=by simp
  have he':e'=(⟨0,by omega⟩,⟨N-2,by omega⟩):=ec (a:=⟨0,by omega⟩) (b:=⟨1,by omega⟩) (c:=⟨N-2,by omega⟩) (d:=⟨N-1,by omega⟩) (by simp) (by simp[N]) (by simp[N]) (ab (ab rfl)) (Z _ _ (by simp[ap,N,cG])
     (by intro h;have:=aC h;simp[T,N] at this))
    (ab (ab (by simp[N])))
    (ab (ac ⟨rfl,by simp[N]⟩)) a5 Y c2
  have b7:N=(I W'+F W'+4)+1:=by simp[N];omega
  let R1:=O b7 (aI (I (true::W')) (F (true::W')));let T1:=O b7 T';have bz:(⟨0,by omega⟩,⟨I W'+F W'+3,by omega⟩)∈T1.1:=by
   rw[aq];convert (by rw[B,he'];exact cl _ _:e'∈T'.1) using 1;ext
   . simp[he']
   . simp[he',N,A,L];omega
  let H:Fin ((I W'+F W'+4)+1)×Fin ((I W'+F W'+4)+1):=
   (⟨I W'+2,by omega⟩,⟨I W'+F W'+4,by omega⟩)
  have d0:H∈R1.1:=by rw[aq,bQ];exact⟨⟨by simp[H],by simp[H]⟩,ac (by simp[H,A])⟩
  have b5:∀f∈R1.1,(f.1.val=I W'+F W'+4\/f.2.val=I W'+F W'+4)↔f=H:=by
   intro f D;rw[aq,bQ] at D;constructor
   . rintro (h1|h2)
     . exfalso;have e1:=D.1.1;have c1:=f.2.isLt;dsimp only at e1;omega
     . rcases D.2 with ⟨_,hb⟩|ha
       . exfalso;simp[A] at hb;omega
       . ext;simp[H,A] at ha ⊢;exact ha;exact h2
   . rintro rfl;right;rfl
  have b6:=iw (by omega) R1 T1 bz H d0 b5;have e3:(⟨I W'+F W'+4-1,by omega⟩:Fin (I W'+F W'+4))=⟨I W'+F W'+3,by omega⟩:=ad (by simp)
  rw[e3] at b6;have a6:aN (I W'+F W'+4) ⟨I W'+F W'+3,by omega⟩ R1=aI (I W') (F W'):=by
   have:=iC (I W') (F W')
   convert this using 2;apply aV;intro f D
   rw[aq,bQ] at D ⊢;refine⟨⟨D.1.1,by intro h;apply D.1.2;simp[A,L] at h ⊢;omega⟩,?_⟩
   simpa[A,L] using D.2
  have a7:aN (I W'+F W'+4) ⟨I W'+F W'+3,by omega⟩ T1=aY W':=by
   apply aV;intro f D;obtain⟨V,G⟩:=ar D;obtain⟨g,hg,rfl⟩:=an V;rw[aq,B,aQ,cr] at hg;rcases hg with hge'|⟨X,E⟩
   . exfalso;have h1:g.1.val=0:=(by have:=aB hge';simpa[he'] using this);have h2:g.2.val=I W'+F W'+3:=(by have:=aC hge';simp[he',N,A,L] at this;omega);apply G.2;simp only[J,aR];split_ifs<;>omega
   . rw[bX] at E ⊢;rw[ap,aQ] at E;rcases E with h1|hrest
     . exfalso;apply X;ext;exact af Prod.fst h1;exact af Prod.snd h1
     . have hb:=aD (by omega) hrest;have d2:g.1.val<=I W'+F W'+3:=(by simp[A,L] at hb;omega);have d3:g.2.val<=I W'+F W'+3:=(by simp[A,L] at hb;omega);have d4:((J (aO (I W'+F W'+4) ⟨I W'+F W'+3,by omega⟩) g).1.val,(J (aO (I W'+F W'+4) ⟨I W'+F W'+3,by omega⟩) g).2.val)=(g.1.val,g.2.val):=by simp[J,aR,d2,d3]
       rw[d4];simpa[show I W'+(F W'+1)+3-1=I W'+F W'+3 by omega] using hrest
  rw[a6,a7] at b6;have a4:(assoc N).dist (aI (I (true::W')) (F (true::W'))) T'=(assoc _).dist R1 T1:=(bk b7 _ _).symm;dsimp only[N] at a4;have hd':=ih ((assoc (I W'+F W'+4)).dist (aI (I W') (F W')) (aY W')) (by omega) W' rfl;have e2:=gr [] true W';simp only[dY] at e2;rw[bY];omega
lemma gz {e:Type*}:∀l:List e,l≠[]->∃u a,l=u++[a]
 | [],h=>be rfl h
 | [a],_=>⟨[],a,rfl⟩
 | x::y::i,_=>by
  obtain⟨u,a,hu⟩:=gz (y::i) (by simp)
  exact⟨x::u,a,by simp[hu]⟩
lemma ff {i:Type*}:∀{a b c d:List i},a++b=c++d->(∃m,a=c++m/\d=m++b)\/(∃m,c=a++m/\b=m++d)
 | [],_,c,_,h=>ac ⟨c,by simp,by simpa using h⟩
 | a,_,[],_,h=>ab ⟨a,by simp,by simpa using h.symm⟩
 | x::a,b,y::c,d,h=>by
  simp only[List.cons_append,ch] at h
  obtain⟨rfl,e⟩:=h
  rcases ff e with ⟨m,rfl,rfl⟩|⟨m,rfl,rfl⟩
  . exact ab ⟨m,rfl,rfl⟩
  . exact ac ⟨m,rfl,rfl⟩
lemma iE {W i B:List Bool} {a b:Bool} (G:a≠b) (C:W=i++a::b::B) {T':Tri (I W+F W+4)} {e e':Fin (I W+F W+4)×Fin (I W+F W+4)} (K:T'.1=insert e' ((aY W).1.erase e)) (he1:e.1.val=1+I i+(if a=false then 1 else 0)) (he2:e.2.val=I W+F W+3-F i-(if a=true then 1 else 0)) (Z:e'.1.val=1+I i+(if b=false then 1 else 0)) (X:e'.2.val=I W+F W+3-F i-(if b=true then 1 else 0)) (hN':I W+F W+4=I (i++b::a::B)+F (i++b::a::B)+4) :O hN' T'=aY (i++b::a::B)/\O hN' (aI (I W) (F W))=aI (I (i++b::a::B)) (F (i++b::a::B)):=by
 let W':=i++b::a::B;have hF':I W'=I W:=by simp[C,W',aX];cases a<;>cases b<;>simp at G ⊢
 have hT':F W'=F W:=by simp[C,W',aT];cases a<;>cases b<;>simp at G ⊢
 dsimp only[W'] at hF' hT';constructor
 . apply aV;intro f E;rw[aq,K,aQ,cr] at E;rw[bX,a8 1 _ W' (by dsimp only[W'];omega)];rcases E with H|⟨Q,N⟩
   . refine⟨i++[b],a::B,by simp[W'],?_⟩
     have h1:f.1.val=e'.1.val:=aB H;have h2:f.2.val=e'.2.val:=aC H;have V:I (i++[b])=I i+(if b=false then 1 else 0):=by cases b<;>simp[aX]
     have Y:F (i++[b])=F i+(if b=true then 1 else 0):=by cases b<;>simp[aT]
     ext<;>(dsimp only[W'];omega)
   . rw[bX] at N;obtain⟨s,t,T,L⟩:=(a8 1 _ W (by omega) _).mp N;have A:f.1.val=1+I s:=af Prod.fst L;have D:f.2.val=I W+F W+3-F s:=af Prod.snd L;rcases ff (C.symm.trans T) with ⟨m,rfl,_⟩|⟨m,rfl,U⟩
     . refine⟨s,m++b::a::B,by simp[W',df],?_⟩
       ext;exact A;dsimp only[W'];omega
     . cases m with
       | nil=>simp only[dP] at A D;refine⟨i,b::a::B,rfl,?_⟩;ext;exact A;dsimp only[W'];omega
       | cons c m1=>
        simp only[List.cons_append,ch] at U;obtain⟨rfl,hm1⟩:=U;cases m1 with
        | nil=>
         exfalso;apply Q;ext
         . dsimp only;simp[aX] at A;cases a<;>simp at he1 A ⊢<;>omega
         . dsimp only;simp[aT] at D;cases a<;>simp at he2 D ⊢<;>omega
        | cons c2 m2=>
         simp only[List.cons_append,ch] at hm1;obtain⟨rfl,rfl⟩:=hm1;refine⟨i++b::a::m2,t,by simp[W',df],?_⟩
         have a4:I (i++b::a::m2)=I (i++a::b::m2):=by simp[aX];cases a<;>cases b<;>simp at G ⊢
         have a5:F (i++b::a::m2)=F (i++a::b::m2):=by simp[aT];cases a<;>cases b<;>simp at G ⊢
         ext<;>(dsimp only[W'];omega)
 . apply aV;intro f E;rw[aq,bQ] at E;rw[bQ];refine⟨⟨E.1.1,by intro h;apply E.1.2;exact⟨h.1,by dsimp;omega⟩⟩,?_⟩
   rcases E.2 with ⟨h1,h2⟩|h1<;>dsimp only at h1
   . dsimp only at h2;left;exact⟨h1,by omega⟩
   . right;omega
lemma iF {p q e i:ℕ} (E:p+q+4=(e+i+4)+1) (k:Fin (e+i+4)) (B:(e+1=p/\i=q/\1<=k.val/\k.val<=e)\/(e=p/\i+1=q/\p+2<=k.val/\k.val<=p+i+2)) :aN (e+i+4) k (O E (aI p q))=aI e i:=by
 apply aV;intro f L;obtain⟨D,A⟩:=ar L;obtain⟨g,C,rfl⟩:=an D;rw[aq,bQ] at C;rw[bQ];refine⟨A,?_⟩;have G:=C.1.1;dsimp only at G;simp only[J,aR];rcases B with ⟨hp',hq',K,H⟩|⟨hp',hq',K,H⟩<;>
  (rcases C.2 with ⟨ha,hb⟩|ha<;>dsimp only at ha;
   . dsimp only at hb;left;exact⟨by split_ifs<;>omega,by split_ifs<;>omega⟩
   . right;split_ifs<;>omega)
lemma iG {W i C:List Bool} {a:Bool} (A:W=i++a::a::C) {T':Tri (I W+F W+4)} {e e':Fin (I W+F W+4)×Fin (I W+F W+4)} (L:T'.1=insert e' ((aY W).1.erase e)) (he1:e.1.val=1+I i+(if a=false then 1 else 0)) (he2:e.2.val=I W+F W+3-F i-(if a=true then 1 else 0)) (a5:I W+F W+4=(I (i++a::C)+F (i++a::C)+4)+1) (k:Fin (I (i++a::C)+F (i++a::C)+4)) (B:k.val=if a=false then 1+I i else I W+F W+3-F i-2) (X:e'.1.val=k.val) (U:e'.2.val=k.val+2) :aN (I (i++a::C)+F (i++a::C)+4) k (O a5 T')=aY (i++a::C):=by
 let W':=i++a::C;have hF':I W=I W'+(if a=false then 1 else 0):=by simp[A,W',aX];cases a<;>simp<;>omega
 have hT':F W=F W'+(if a=true then 1 else 0):=by simp[A,W',aT];cases a<;>simp<;>omega
 apply aV;intro f hf;obtain⟨V,N⟩:=ar hf;obtain⟨g,Y,rfl⟩:=an V;rw[aq,L,aQ,cr] at Y;rcases Y with hge'|⟨T,K⟩
 . exfalso;have h1:g.1.val=k.val:=by rw[←X];exact aB hge'
   have h2:g.2.val=k.val+2:=(by rw[←U];exact aC hge');have hd1:=N.1;simp only[J,aR] at hd1;split_ifs at hd1<;>omega
 . rw[bX] at K ⊢;obtain⟨s,t,Z,Q⟩:=(a8 1 _ W (by omega) _).mp K;have E:g.1.val=1+I s:=af Prod.fst Q;have D:g.2.val=I W+F W+3-F s:=af Prod.snd Q;have a4:=aD (by omega) K;dsimp only at a4;have G:I i+(if a=false then 2 else 0)<=I W:=by simp[A,aX];cases a<;>simp<;>omega
   have H:F i+(if a=true then 2 else 0)<=F W:=by simp[A,aT];cases a<;>simp<;>omega
   rw[a8 1 _ W' (by omega)];rcases ff (A.symm.trans Z) with ⟨m,rfl,_⟩|⟨m,rfl,hm⟩
   . refine⟨s,m++a::C,by simp[W',df],?_⟩
     have b4:I (s++m)=I s+I m:=aX s m;have b5:F (s++m)=F s+F m:=aT s m;cases a<;>(simp only[Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,add_zero] at B hF' hT' G H;ext<;>(dsimp only[W'] at hF' hT' ⊢;simp only[J,aR] at E D ⊢;split_ifs<;>omega))
   . cases m with
     | nil=>simp only[dP] at E D;refine⟨i,a::C,rfl,?_⟩;cases a<;>(simp only[Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,add_zero] at B hF' hT' G H;ext<;>(dsimp only[W'] at hF' hT' ⊢;simp only[J,aR] at E D ⊢;split_ifs<;>omega))
     | cons c m1=>
      simp only[List.cons_append,ch] at hm;obtain⟨rfl,hm1⟩:=hm;cases m1 with
      | nil=>
       exfalso;apply T;ext
       . dsimp only;simp[aX] at E;cases a<;>simp at he1 E ⊢<;>omega
       . dsimp only;simp[aT] at D;cases a<;>simp at he2 D ⊢<;>omega
      | cons c2 m2=>
       simp only[List.cons_append,ch] at hm1;obtain⟨rfl,rfl⟩:=hm1;refine⟨i++a::m2,t,by simp[W',df],?_⟩
       have a6:I (i++a::a::m2)=I (i++a::m2)+(if a=false then 1 else 0):=by simp[aX];cases a<;>simp<;>omega
       have b3:F (i++a::a::m2)=F (i++a::m2)+(if a=true then 1 else 0):=by simp[aT];cases a<;>simp<;>omega
       have a7:I i+(if a=false then 2 else 0)<=I (i++a::a::m2):=by simp[aX];cases a<;>simp<;>omega
       have b0:F i+(if a=true then 2 else 0)<=F (i++a::a::m2):=by simp[aT];cases a<;>simp<;>omega
       cases a<;>(simp only[Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,add_zero] at B hF' hT' G H a6 b3 a7 b0;ext<;>(dsimp only[W'] at hF' hT' ⊢;simp only[J,aR] at E D ⊢;split_ifs<;>omega))
lemma kx (W:List Bool) :W.length+1+P W<=(assoc (I W+F W+4)).dist (aI (I W) (F W)) (aY W):=by
 suffices ∀d:ℕ,∀W:List Bool,(assoc (I W+F W+4)).dist (aI (I W) (F W)) (aY W)=d->W.length+1+P W<=d from this _ W rfl
 intro d;induction d using Nat.strongRecOn with
 | ind d ih=>
  intro W hd;cases W with
  | nil=>
   have e6:=iu (by omega) (aI (I []) (F [])) (aY []);have h13:((⟨1,by omega⟩:Fin (I []+F []+4)),(⟨3,by omega⟩:Fin (I []+F []+4)))∈ (aY []).1 \ (aI (I []) (F [])).1:=by rw[mem_sdiff,bX,bQ];exact⟨by simp[ap],by intro h;rcases h.2 with ⟨a,_⟩|a<;>simp at a⟩
   have h8:1<=((aY []).1 \ (aI (I []) (F [])).1).card:=one_le_card.mpr ⟨_,h13⟩;simp only[List.length_nil,P,zero_add];omega
  | cons x0 W0=>
   let W:=x0::W0;let p:=I W;let q:=F W;let N:=p+q+4;have g0:aI p q≠aY W:=by
    intro g3;have h1:(⟨1,by omega⟩,⟨N-1,by omega⟩)∈(aY W).1:=by rw[bX];exact cG 1 (N-1) W
    rw[←g3,bQ] at h1;rcases h1.2 with ⟨a,_⟩|a<;>simp at a
   obtain⟨T',hadj,bz⟩:=iv (by omega) g0;obtain⟨e,e',Y,b4,d3⟩:=eC (by omega) hadj;have f1:e∈(aY W).1:=(cq (Y▸ct e)).1;rw[bX] at f1;obtain⟨u,v,cs,bs⟩:=(a8 1 (N-1) W (by omega) _).mp f1;have G:T'.1=insert e' ((aY W).1.erase e):=fM Y b4;have E:∀a b:Fin N,(a.val,b.val)∈ap 1 (N-1) W->(a,b)≠e->cK (aY W) e a b:=fun a b hmem hne'=>ac ⟨(bX W _).mpr hmem,hne'⟩;cases u with
   | nil=>
    have he0:e=(⟨1,by omega⟩,⟨N-1,by omega⟩):=by ext;exact af Prod.fst bs;exact af Prod.snd bs
    have d4:(⟨1,by omega⟩,⟨N-1,by omega⟩)∉T'.1:=by rw[←he0];exact (cq (Y▸ct e)).2
    dsimp only[W,p,q,N] at bz hadj d4;exact iD (x0::W0) (by simp) ih T' hadj (by omega) d4
   | cons u0 f3=>
    cases v with
    | nil=>
     let W':=W.reverse.map (!·);have e2:=iA W;have hF':I W'=q:=(by dsimp only[W',q];rw[cc,dA]);have hT':F W'=p:=(by dsimp only[W',p];rw[b9,dk]);have a6:N=I W'+F W'+4:=(by dsimp only[N];omega);let T'':=O a6 (az (q+2) T');have hadj'':(assoc (I W'+F W'+4)).Adj (aY W') T'':=by
      rw[←e2.2];have g1:(assoc N).Adj (az (q+2) (aY W)) (az (q+2) T'):=(dZ N (q+2)).map_rel_iff.mpr hadj;have h0:=(dw (by omega)).mp g1;rw[dw (by omega)];have f2:(O a6 (az (q+2) (aY W))).1 \ T''.1=((az (q+2) (aY W)).1 \ (az (q+2) T').1).image (fun x=>(Fin.cast a6 x.1,Fin.cast a6 x.2)):=by
       ext f;simp only[mem_sdiff,aq,bc,T''];constructor
       . rintro⟨h1,h2⟩;exact⟨_,⟨h1,h2⟩,by ext<;>simp⟩
       . rintro⟨x,⟨h1,h2⟩,rfl⟩;simpa using ⟨h1,h2⟩
      rw[f2,cM _ (fun a b h=>al (by simpa using af Prod.fst h) (by simpa using af Prod.snd h))];exact h0
     have hdist'':(assoc (I W'+F W'+4)).dist (aI (I W') (F W')) T''+1=d:=(by rw[←e2.1];dsimp only[T''];rw[bk,eu];dsimp only[W,p,q,N] at bz ⊢;omega);have d6:(⟨1,by omega⟩,⟨I W'+F W'+3,by omega⟩)∉T''.1:=by
      intro e5;rw[aq] at e5;obtain⟨g,d0,e6⟩:=an e5;have he1:e.1.val=p+1:=(by have:=af Prod.fst bs;simp only[dP] at cs;rw[←cs] at this;dsimp only[p] at*;omega);have he2:e.2.val=p+3:=(by have:=af Prod.snd bs;simp only[dP] at cs;rw[←cs] at this;dsimp only[N,p,q] at*;omega);have e4:g=e:=by
       have d5:=af (aA (p+2)) e6;have g2:aA (p+2) (aA (q+2) g)=g:=(by rw[dx,show q+2+(p+2)=N by omega,fX (le_of_lt (b8 (T'.2.1 g d0)))]);rw[g2] at d5
       have h7:N=p+q+4:=rfl;have h1:(1+(p+2))%N=p+3:=(by rw[aW (show 1+(p+2) < N by omega)];omega);have h2:((I W'+F W'+3)+(p+2))%N=p+1:=by have fc:(I W'+F W'+3)+(p+2)=N+(p+1):=(by omega);rw[fc,di];exact aW (by omega)
       let c3:aK N:=(⟨1,by omega⟩,⟨I W'+F W'+3,by omega⟩)
       have e0:(ak (p+2) c3.1).val=p+3:=h1;have e3:(ak (p+2) c3.2).val=p+1:=h2;have hlt:¬ak (p+2) c3.1<=ak (p+2) c3.2:=(by simp only[bb,e0,e3];omega);have hinv':g=aA (p+2) c3:=d5;unfold aA bu at hinv';rw[aj hlt] at hinv';exact al (ad (by rw[he1,aB hinv'];exact e3)) (ad (by rw[he2,aC hinv'];exact e0))
      rw[e4] at d0;exact (cq (Y▸ct e)).2 d0
     have e1:=iD W' (by simp[W',W]) ih T'' hadj'' hdist'' d6;have hlenW':W'.length=W.length:=(by simp[W']);have hPW':P W'=P W:=iz W;rw[hlenW',hPW'] at e1;exact e1
    | cons b Q=>
     obtain⟨C,a,c0⟩:=gz (u0::f3) (by simp);have B:W=C++a::b::Q:=(by rw[cs,c0];simp);have b3:p=I C+I (a::b::Q):=(by dsimp only[p];rw[B,aX]);have a4:q=F C+F (a::b::Q):=(by dsimp only[q];rw[B,aT]);have h6:N=p+q+4:=rfl;have b7:(assoc N).dist (aI p q) T'+1=d:=(by dsimp only[W,p,q,N] at bz ⊢;omega);have Z:e.1.val=1+I C+(if a=false then 1 else 0):=by have:=af Prod.fst bs;rw[c0,aX] at this;cases a<;>simp at this ⊢<;>omega
     have a5:e.2.val=N-1-F C-(if a=true then 1 else 0):=by have:=af Prod.snd bs;rw[c0,aT] at this;cases a<;>simp at this ⊢<;>omega
     have a7:(1+I C,N-1-F C)∈ap 1 (N-1) W:=(by rw[a8 1 (N-1) W (by omega)];exact⟨C,a::b::Q,B,rfl⟩);have b0:(1+I (C++[a,b]),N-1-F (C++[a,b]))∈ap 1 (N-1) W:=(by rw[a8 1 (N-1) W (by omega)];exact⟨C++[a,b],Q,by rw[B];simp,rfl⟩);cases a<;>cases b
     . simp only[cb,bW] at b3 a4;have A:e.1.val=2+I C:=(by simp at Z;omega);have i:e.2.val=N-1-F C:=(by simp at a5;omega);have he':e'=(⟨e.1.val-1,by omega⟩,⟨e.1.val+1,by omega⟩):=ec (a:=⟨e.1.val-1,by omega⟩) (b:=e.1) (c:=⟨e.1.val+1,by omega⟩) (d:=e.2) (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) (ab (ab (by dsimp;omega))) (ab (ab rfl)) (E _ _ (by convert b0 using 1;ext<;>simp[aX,aT,A,i]<;>omega)
          (by intro h;have:=aB h;dsimp only at this;omega))
         (E _ _ (by convert a7 using 1;ext<;>simp[A,i]<;>omega) (by intro h;have:=aB h;dsimp only at this;omega))
         Y b4 d3
       let W':=C++false::Q;have hF':I W'=p-1:=(by simp[W',aX];omega);have hT':F W'=q:=(by simp[W',aT];omega);have L:N=(I W'+F W'+4)+1:=(by omega);let R1:=O L (aI p q);let T1:=O L T';let k:Fin (I W'+F W'+4):=⟨e.1.val-1,by omega⟩
       have D:k.val=e.1.val-1:=rfl;have c2:k.val+1 < I W'+F W'+4:=(by omega);have c1:(⟨k.val,by omega⟩,⟨k.val+2,by omega⟩)∈T1.1:=by rw[aq];convert (by rw[G,he'];exact cl _ _:e'∈T'.1) using 1;rw[he'];ext<;>dsimp only<;>omega
       let K:Fin ((I W'+F W'+4)+1)×Fin ((I W'+F W'+4)+1):=(⟨0,by omega⟩,⟨k.val+1,by omega⟩)
       have d1:K∈R1.1:=(by rw[aq,bQ];exact⟨⟨by dsimp only[K];omega,by dsimp only[K];omega⟩,ab ⟨rfl,by dsimp only[K];omega⟩⟩);have b6:∀f∈R1.1,(f.1.val=k.val+1\/f.2.val=k.val+1)↔f=K:=by
        intro f hf;rw[aq,bQ] at hf;have h4:=hf.1.1;dsimp only at h4;constructor
        . rintro (h1|h2)
          . exfalso;rcases hf.2 with ⟨ha,_⟩|ha<;>dsimp only at ha<;>omega
          . rcases hf.2 with ⟨ha,_⟩|ha
            . ext;exact ha;exact h2
            . exfalso;dsimp only at ha;omega
        . rintro rfl;right;rfl
       have d2:=(ei (by omega) k c2 R1 T1 c1 K d1 b6 (ci (by omega) _ _)).2;have U:aN (I W'+F W'+4) k R1=aI (I W') (F W'):=iF L k (ab ⟨by omega,hT',by omega,by omega⟩)
       have X:aN (I W'+F W'+4) k T1=aY W':=iG B G (by simp[A];omega) (by simp[i];omega) L k (by simp[D,A]) (by simp[he',D]) (by simp[he',D];omega);rw[U,X] at d2;have b5:(assoc N).dist (aI p q) T'=(assoc _).dist R1 T1:=(bk L _ _).symm;have hd':=ih ((assoc (I W'+F W'+4)).dist (aI (I W') (F W')) (aY W')) (by omega) W' rfl;have h5:P (C++false::false::Q)<=P W'+1:=gr C false (false::Q);have H:W.length=W'.length+1:=(by simp[B,W'];omega);change W.length+1+P W<=d;rw[B] at H ⊢;omega
     . simp only[cb,bW,cf,bP] at b3 a4;have A:e.1.val=2+I C:=(by simp at Z;omega);have i:e.2.val=N-1-F C:=(by simp at a5;omega);have he':e'=(⟨e.1.val-1,by omega⟩,⟨e.2.val-1,by omega⟩):=ec (a:=⟨e.1.val-1,by omega⟩) (b:=e.1) (c:=⟨e.2.val-1,by omega⟩) (d:=e.2) (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) (ab (ab (by dsimp;omega))) (E _ _ (by convert b0 using 1;ext<;>simp[aX,aT,A,i]<;>omega)
          (by intro h;have:=aC h;dsimp only at this;omega))
         (ab (ab (by dsimp;omega)))
         (E _ _ (by convert a7 using 1;ext<;>simp[A,i]<;>omega) (by intro h;have:=aB h;dsimp only at this;omega))
         Y b4 d3
       let W':=C++true::false::Q;have hN':I W+F W+4=I W'+F W'+4:=(by simp[B,W',aX,aT]);obtain⟨T,V⟩:=iE (by decide) B G (by simp[A];omega) (by dsimp only[N,p,q] at i;simp[i]) (by simp[he',A]) (by dsimp only[N,p,q] at i;simp[he',i]) hN';have hd':=ih (d-1) (by omega) W' (by
           have b5:=bk hN' (aI p q) T';rw[V,T] at b5;rw[b5];have hstep':(assoc (I W+F W+4)).dist (aI p q) T'+1=d:=b7;omega)
       have h3:P (C++false::true::Q)<=P W'+1:=ic C false true Q;have H:W.length=W'.length:=(by simp[B,W']);change W.length+1+P W<=d;rw[B] at H ⊢;omega
     . simp only[cb,bW,cf,bP] at b3 a4;have A:e.1.val=1+I C:=(by simp at Z;omega);have i:e.2.val=N-1-F C-1:=(by simp at a5;omega);have he':e'=(⟨e.1.val+1,by omega⟩,⟨e.2.val+1,by omega⟩):=ev (a:=e.1) (b:=⟨e.1.val+1,by omega⟩) (c:=e.2) (d:=⟨e.2.val+1,by omega⟩) (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) (ab (ab rfl)) (E _ _ (by convert b0 using 1;ext<;>simp[aX,aT,A,i]<;>omega)
          (by intro h;have:=aB h;dsimp only at this;omega))
         (ab (ab rfl))
         (E _ _ (by convert a7 using 1;ext<;>simp[A,i]<;>omega) (by intro h;have:=aC h;dsimp only at this;omega))
         Y b4 d3
       let W':=C++false::true::Q;have hN':I W+F W+4=I W'+F W'+4:=(by simp[B,W',aX,aT]);obtain⟨T,V⟩:=iE (by decide) B G (by simp[A]) (by dsimp only[N,p,q] at i;simp[i]) (by simp[he',A]) (by dsimp only[N,p,q] at i;simp[he',i];omega) hN';have hd':=ih (d-1) (by omega) W' (by
           have b5:=bk hN' (aI p q) T';rw[V,T] at b5;rw[b5];have hstep':(assoc (I W+F W+4)).dist (aI p q) T'+1=d:=b7;omega)
       have h3:P (C++true::false::Q)<=P W'+1:=ic C true false Q;have H:W.length=W'.length:=(by simp[B,W']);change W.length+1+P W<=d;rw[B] at H ⊢;omega
     . simp only[cf,bP] at b3 a4;have A:e.1.val=1+I C:=(by simp at Z;omega);have i:e.2.val=N-1-F C-1:=(by simp at a5;omega);have he':e'=(⟨e.2.val-1,by omega⟩,⟨e.2.val+1,by omega⟩):=ev (a:=e.1) (b:=⟨e.2.val-1,by omega⟩) (c:=e.2) (d:=⟨e.2.val+1,by omega⟩) (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) (E _ _ (by convert b0 using 1;ext<;>simp[aX,aT,A,i]<;>omega)
          (by intro h;have:=aC h;dsimp only at this;omega))
         (ab (ab (by dsimp;omega))) (ab (ab rfl))
         (E _ _ (by convert a7 using 1;ext<;>simp[A,i]<;>omega) (by intro h;have:=aC h;dsimp only at this;omega))
         Y b4 d3
       let W':=C++true::Q;have hF':I W'=p:=(by simp[W',aX];omega);have hT':F W'=q-1:=(by simp[W',aT];omega);have L:N=(I W'+F W'+4)+1:=(by omega);let R1:=O L (aI p q);let T1:=O L T';let k:Fin (I W'+F W'+4):=⟨e.2.val-1,by omega⟩
       have D:k.val=e.2.val-1:=rfl;have c2:k.val+1 < I W'+F W'+4:=(by omega);have c1:(⟨k.val,by omega⟩,⟨k.val+2,by omega⟩)∈T1.1:=by rw[aq];convert (by rw[G,he'];exact cl _ _:e'∈T'.1) using 1;rw[he'];ext<;>dsimp only<;>omega
       let K:Fin ((I W'+F W'+4)+1)×Fin ((I W'+F W'+4)+1):=(⟨p+2,by omega⟩,⟨k.val+1,by omega⟩)
       have d1:K∈R1.1:=(by rw[aq,bQ];exact⟨⟨by dsimp only[K];omega,by dsimp only[K];omega⟩,ac rfl⟩);have b6:∀f∈R1.1,(f.1.val=k.val+1\/f.2.val=k.val+1)↔f=K:=by
        intro f hf;rw[aq,bQ] at hf;constructor
        . rintro (h1|h2)
          . exfalso;rcases hf.2 with ⟨ha,_⟩|ha<;>dsimp only at ha<;>omega
          . rcases hf.2 with ⟨_,hb⟩|ha
            . exfalso;dsimp only at hb;omega
            . ext;exact ha;exact h2
        . rintro rfl;right;rfl
       have d2:=(ei (by omega) k c2 R1 T1 c1 K d1 b6 (ci (by omega) _ _)).2;have U:aN (I W'+F W'+4) k R1=aI (I W') (F W'):=iF L k (ac ⟨hF',by omega,by omega,by omega⟩)
       have X:aN (I W'+F W'+4) k T1=aY W':=iG B G (by simp[A]) (by simp[i];omega) L k (by simp[D,i];omega) (by simp[he',D]) (by simp[he',D];omega);rw[U,X] at d2;have b5:(assoc N).dist (aI p q) T'=(assoc _).dist R1 T1:=(bk L _ _).symm;have hd':=ih ((assoc (I W'+F W'+4)).dist (aI (I W') (F W')) (aY W')) (by omega) W' rfl;have h5:P (C++true::true::Q)<=P W'+1:=gr C true (true::Q);have H:W.length=W'.length+1:=(by simp[B,W'];omega);change W.length+1+P W<=d;rw[B] at H ⊢;omega
lemma ky (W:List Bool) :(assoc (I W+F W+4)).dist (aI (I W) (F W)) (aY W)<=W.length+1+P W:=by
 have Q:∀u v:List Bool,(assoc (I (u++v)+F (u++v)+4)).dist (aI (I (u++v)) (F (u++v))) (aY (u++v))<=u.length+F u+(assoc (I v+F v+4)).dist (aI (I v) (F v)) (aY v):=by
  intro u;induction u with
  | nil=>intro v;simp
  | cons a u ih=>
   intro v;cases a with
   | false=>
    let W':=u++v;let N:=I (false::W')+F (false::W')+4;have A:I (false::W')=I W'+1:=(by simp);have C:F (false::W')=F W':=(by simp);have H:N-(2-0)+1=I W'+F W'+4:=(by simp[N];omega);have i:IsDiag N (⟨0,by omega⟩,⟨2,by omega⟩):=⟨by simp,by simp[N]⟩
    let T':Tri N:=a9 (a:=⟨0,by omega⟩) (b:=⟨2,by omega⟩) i
     (br (2-0+1) (by omega)) (O H.symm (aY W'))
    have hadj:(assoc N).Adj (aY (false::W')) T':=by
     refine dH (by omega) (d:=(⟨1,by omega⟩,⟨N-1,by omega⟩)) ((bX (false::W') _).mpr (cG 1 (N-1) (false::W'))) ?_ ?_
     . intro hmem;simp only[T',a9,aQ,bi,bc] at hmem;rcases hmem with h1|(⟨x,B,_⟩|⟨x,_,h2⟩)
       . have:=aB h1;simp at this
       . have:=cV (by omega) (br (2-0+1) (by omega));have he:(br (2-0+1) (by omega)).1=∅:=dh.mp (by omega);rw[he] at B;exact bE _ B
       . have:=aB h2;simp only[J,bv] at this;split_ifs at this<;>omega
     . intro e he K;rw[bX,ap,aQ] at he;rcases he with h1|hrest
       . exfalso;apply K;ext;exact af Prod.fst h1;exact af Prod.snd h1
       . have hb:=aD (by omega) hrest;let x:Fin (N-(2-0)+1)×Fin (N-(2-0)+1):=(⟨e.1.val-1,by omega⟩,⟨e.2.val-1,by omega⟩)
         have B:x∈(O H.symm (aY W')).1:=by
          rw[aq,bX];obtain⟨s,t,d3,b5⟩:=(a8 2 (N-1) W' (by omega) _).mp hrest;rw[a8 1 _ W' (by omega)];refine⟨s,t,d3,al ?_ ?_⟩
          . simp[x];have:=af Prod.fst b5;omega
          . simp[x,N];have:=af Prod.snd b5;omega
         refine ca (bR _ (aL ⟨x,B,?_⟩));ext<;>(simp only[J,bv,x];split_ifs<;>omega)
    have b4:=dJ i (aI (I (false::W')) (F (false::W'))) T' ((bQ _ _ _).mpr ⟨i,ab ⟨rfl,by simp⟩⟩) (cl _ _)
    have h3:=eb rfl (bh (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ i.1 (aI (I (false::W')) (F (false::W')))) (bh (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ i.1 T')
    have a6:=iB W';have Y:O H (aG (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ i.1 T')=aY W':=by dsimp only[T'];rw[ej i,ba,ce]
    have T:=bk H (aG (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ i.1 (aI (I (false::W')) (F (false::W')))) (aG (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ i.1 T')
    rw[a6,Y] at T;have G:=ea (by omega) (R:=aI (I (false::W')) (F (false::W'))) hadj;dsimp only at b4;rw[b4,h3,zero_add,←T] at G;have c2:=ih v;dsimp only[N,W'] at G;simp only[List.cons_append,bY,bW] at*;omega
   | true=>
    let W':=u++v;let N:=I (true::W')+F (true::W')+4;have A:I (true::W')=I W':=(by simp);have C:F (true::W')=F W'+1:=(by simp);have H:N=(I W'+F W'+4)+1:=(by simp[N];omega);let T':Tri N:=a9 (a:=⟨0,by omega⟩) (b:=⟨N-2,by omega⟩) ⟨by simp[N],by simp[N]⟩
     (O (by omega:I W'+F W'+4=(N-2)-0+1) (aY W')) (br (N-(N-2-0)+1) (by omega))
    have hadj:(assoc N).Adj (aY (true::W')) T':=by
     refine dH (by omega) (d:=(⟨1,by omega⟩,⟨N-1,by omega⟩)) ((bX (true::W') _).mpr (cG 1 (N-1) (true::W'))) ?_ ?_
     . intro hmem;simp only[T',a9,aQ,bi,bc] at hmem;rcases hmem with h1|(⟨x,_,h2⟩|⟨x,B,_⟩)
       . have:=aB h1;simp at this
       . have:=aC h2;simp only[J,bG] at this;omega
       . have:=cV (by omega) (br (N-(N-2-0)+1) (by omega));have he:(br (N-(N-2-0)+1) (by omega)).1=∅:=dh.mp (by omega);rw[he] at B;exact bE _ B
     . intro e he K;rw[bX,ap,aQ] at he;rcases he with h1|hrest
       . exfalso;apply K;ext;exact af Prod.fst h1;exact af Prod.snd h1
       . have X:F W'<=I (true::W')+F (true::W')+3-1:=by simp[A,C];omega
         have hb:=aD X hrest;let x:Fin ((N-2)-0+1)×Fin ((N-2)-0+1):=(⟨e.1.val,by omega⟩,⟨e.2.val,by omega⟩)
         have B:x∈(O (by omega:I W'+F W'+4=(N-2)-0+1) (aY W')).1:=(by rw[aq,bX];have b3:I (true::W')+F (true::W')+3-1=I W'+F W'+3:=(by omega);rw[b3] at hrest;exact hrest);refine ca (bJ _ (aL ⟨x,B,?_⟩));exact al (ad (by rw[J];dsimp only[x];rw[bG];simp)) (ad (by rw[J];dsimp only[x];rw[bG];simp))
    let R1:=O H (aI (I (true::W')) (F (true::W')));let T1:=O H T';have b0:(⟨0,by omega⟩,⟨I W'+F W'+3,by omega⟩)∈T1.1:=by
     rw[aq];have a7:(⟨0,by omega⟩,⟨N-2,by omega⟩)∈T'.1:=cl _ _
     convert a7 using 1
     exact al (ad rfl) (ad (by dsimp only[N];omega))
    let D:Fin ((I W'+F W'+4)+1)×Fin ((I W'+F W'+4)+1):=(⟨I W'+2,by omega⟩,⟨I W'+F W'+4,by omega⟩)
    have b7:D∈R1.1:=(by rw[aq,bQ];exact⟨⟨by simp[D],by simp[D]⟩,ac (by simp[D,A])⟩);have a4:∀f∈R1.1,(f.1.val=I W'+F W'+4\/f.2.val=I W'+F W'+4)↔f=D:=by
     intro f E;rw[aq,bQ] at E;constructor
     . rintro (h1|h2)
       . exfalso;have cs:=E.1.1;have e0:=f.2.isLt;dsimp only at cs;omega
       . rcases E.2 with ⟨_,hb⟩|ha
         . exfalso;simp[A] at hb;omega
         . ext;simpa[D,A] using ha;exact h2
     . rintro rfl;right;rfl
    have L:=iw (by omega) R1 T1 b0 D b7 a4;have d0:(⟨I W'+F W'+4-1,by omega⟩:Fin (I W'+F W'+4))=⟨I W'+F W'+3,by omega⟩:=ad (by simp)
    rw[d0] at L;have U:aN (I W'+F W'+4) ⟨I W'+F W'+3,by omega⟩ R1=aI (I W') (F W'):=by
     have:=iC (I W') (F W')
     convert this using 2;apply aV;intro f E
     rw[aq,bQ] at E ⊢;refine⟨⟨E.1.1,by intro h;apply E.1.2;simp[A,C] at h ⊢;omega⟩,?_⟩
     simpa[A,C] using E.2
    have V:aN (I W'+F W'+4) ⟨I W'+F W'+3,by omega⟩ T1=aY W':=by
     apply aV;intro f E;obtain⟨bs,Z⟩:=ar E;obtain⟨g,hg,rfl⟩:=an bs;rw[aq] at hg;simp only[T',a9,aQ,bi,bc] at hg;rcases hg with h1|(⟨x,B,h2⟩|⟨x,B,_⟩)
     . exfalso;have ha:g.1.val=0:=by have:=aB h1;simpa using this
       have hb:g.2.val=I W'+F W'+3:=(by have:=aC h1;simp[N,A,C] at this;exact this);apply Z.2;simp only[J,aR];split_ifs<;>omega
     . rw[aq,bX] at B;rw[bX];have c3:g.1.val=x.1.val:=(by have:=aB h2;simp only[J,bG] at this;omega);have d1:g.2.val=x.2.val:=(by have:=aC h2;simp only[J,bG] at this;omega);have b6:g.1.val<=I W'+F W'+3:=(by have:=x.1.isLt;simp[N,A,C] at this;omega);have bz:g.2.val<=I W'+F W'+3:=(by have:=x.2.isLt;simp[N,A,C] at this;omega);have c0:((J (aO (I W'+F W'+4) ⟨I W'+F W'+3,by omega⟩) g).1.val,(J (aO (I W'+F W'+4) ⟨I W'+F W'+3,by omega⟩) g).2.val)=(x.1.val,x.2.val):=al (by rw[J];dsimp only;rw[aR];dsimp only;rw[ao b6,c3]) (by rw[J];dsimp only;rw[aR];dsimp only;rw[ao bz,d1])
       rw[c0];exact B
     . exfalso;have:=cV (by omega) (br (N-(N-2-0)+1) (by omega));have he:(br (N-(N-2-0)+1) (by omega)).1=∅:=dh.mp (by omega);rw[he] at B;exact bE _ B
    rw[U,V] at L;have G:=ea (by omega) (R:=aI (I (true::W')) (F (true::W'))) hadj;have T:(assoc N).dist (aI (I (true::W')) (F (true::W'))) T'=(assoc _).dist R1 T1:=(bk H _ _).symm;have c2:=ih v;dsimp only[N,W'] at G T L;simp only[List.cons_append,bY,bP] at*;omega
 obtain⟨u,v,d2,hp⟩:=d9 W;rw[←hp,←d2];have h1:=Q u v;let v':=v.reverse.map (!·);have a5:=iA v;have h2:(assoc (I v'+F v'+4)).dist (aI (I v') (F v')) (aY v')<=v'.length+F v'+(assoc (I []+F []+4)).dist (aI (I []) (F [])) (aY []):=Eq.mp (af (fun z=>(assoc (I z+F z+4)).dist (aI (I z) (F z)) (aY z)<=v'.length+F v'+(assoc (I []+F []+4)).dist (aI (I []) (F [])) (aY [])) (dP v')) (Q v' []);have d5:(assoc (I []+F []+4)).dist (aI (I []) (F [])) (aY [])<=1:=by
  have hadj:(assoc (I []+F []+4)).Adj (aI (I []) (F [])) (aY []):=by
   refine dH (by omega) (d:=(⟨0,by omega⟩,⟨2,by omega⟩)) ((bQ _ _ _).mpr ⟨⟨by simp,by simp⟩,ab ⟨rfl,by simp⟩⟩) (by rw[bX];simp[ap]) ?_
   intro e he K;exfalso;rw[bQ] at he;have h1:=he.1.1;have h2:=he.1.2;have hlt:=e.2.isLt;rcases he.2 with ⟨ha,hb⟩|ha<;>apply K<;>ext<;>simp at*<;>omega
  exact (assoc _).dist_le (dB hadj .nil)
 have d4:(assoc (I v+F v+4)).dist (aI (I v) (F v)) (aY v)=(assoc (I v'+F v'+4)).dist (aI (I v') (F v')) (aY v'):=by rw[←a5.1,←a5.2,bk,eu]
 have c1:v'.length=v.length:=by simp[v']
 have d6:F v'=I v:=by dsimp only[v'];rw[b9,dk]
 rw[List.length_append];omega
def fg (p q:ℕ) (d:Fin (p+q+5)×Fin (p+q+5)):Prop:=IsDiag (p+q+5) d/\((d.1.val=0/\d.2.val<=p+2)\/(p+2<=d.1.val/\d.2.val=p+q+4))
instance decidableIsOutRootDiag (p q:ℕ) (d:Fin (p+q+5)×Fin (p+q+5)) :Decidable (fg p q d):=by unfold fg;infer_instance
def av (p q:ℕ):Tri (p+q+5):=dd (by omega) (univ.filter (fg p q)) (fun _ hd=>(ar hd).2.1) (fun _ h₁ _ h₂ hcr=>by
   have p₁:=(ar h₁).2;have p₂:=(ar h₂).2
   rcases hcr with ⟨c1,c2,c3⟩|⟨c1,c2,c3⟩<;>simp only[au] at c1 c2 c3<;>
   rcases p₁.2 with ⟨a1,b1⟩|⟨a1,b1⟩<;>rcases p₂.2 with ⟨a2,b2⟩|⟨a2,b2⟩<;>omega)
  (by
      let S1:=(Icc 2 (p+2)).attach.image fun j=>
       ((⟨0,by omega⟩:Fin (p+q+5)),(⟨j.1,by have:=(mem_Icc.mp j.2).2;omega⟩:Fin (p+q+5)))
      let S2:=(Icc (p+2) (p+q+2)).attach.image fun j=>
       ((⟨j.1,by have:=(mem_Icc.mp j.2).2;omega⟩:Fin (p+q+5)),(⟨p+q+4,by omega⟩:Fin (p+q+5)))
      have heq:univ.filter (fg p q)=S1∪S2:=by
       ext d;simp only[bD,bp,true_and,bi,bc,mem_attach,Subtype.exists,mem_Icc,S1,S2];constructor
       . rintro⟨hd,⟨h1,h2⟩|⟨h1,h2⟩⟩
         . left;exact⟨d.2.val,⟨by have:=hd.1;omega,h2⟩,al (ad h1.symm) rfl⟩
         . right;exact⟨d.1.val,⟨h1,by have:=hd.1;omega⟩,al rfl (ad h2.symm)⟩
       . rintro (⟨j,⟨h1,h2⟩,rfl⟩|⟨j,⟨h1,h2⟩,rfl⟩)
         . exact⟨⟨by dsimp;omega,by dsimp;omega⟩,ab ⟨rfl,h2⟩⟩
         . exact⟨⟨by dsimp;omega,by dsimp;omega⟩,ac ⟨h1,rfl⟩⟩
      have e:Disjoint S1 S2:=dg.mpr fun d h1 h2=>by
       obtain⟨_,_,rfl⟩:=an h1;obtain⟨i,_,h⟩:=an h2;have A:=(mem_Icc.mp i.2).1
       have:=aB h;dsimp at this;omega
      rw[heq,card_union_of_disjoint e,cM _ (fun _ _ h=>cN (aC h)),cM _ (fun _ _ h=>cN (aB h)),card_attach,card_attach,Nat.card_Icc,Nat.card_Icc];omega)
lemma bT (p q:ℕ) (d:Fin (p+q+5)×Fin (p+q+5)) :d∈(av p q).1↔fg p q d:=by simp[av,dd]
def eN (t:ℕ) (W:List Bool):bf (ℕ×ℕ):=
 let N:=(t-1+I W)+F W+5
 (Icc 1 t).image (fun i=>(i,N-1))∪ap t (N-2) W
def aU (t:ℕ) (ht:1<=t) (W:List Bool):Tri ((t-1+I W)+F W+5):=
 let N:=(t-1+I W)+F W+5
 have hS:∀p∈eN t W,1<=p.1/\p.1+2<=p.2/\p.2 < N:=fun p hp=>by
  simp only[eN,bi,bc,mem_Icc] at hp
  rcases hp with ⟨i,⟨h1,h2⟩,rfl⟩|hL
  . omega
  . have:=aD (by omega) hL;omega
 dd (by omega) ((eN t W).attach.image fun p=>(⟨p.1.1,by have:=hS p.1 p.2;omega⟩,⟨p.1.2,by have:=hS p.1 p.2;omega⟩)) (fun d hd=>by obtain⟨p,_,rfl⟩:=an hd;have:=hS p.1 p.2;exact⟨by dsimp;omega,by dsimp;omega⟩) (fun d₁ h₁ d₂ h₂=>by
   obtain⟨p,_,rfl⟩:=an h₁;obtain⟨q,_,rfl⟩:=an h₂
   have hp:=p.2;have hq:=q.2
   simp only[eN,bi,bc,mem_Icc] at hp hq
   rintro (⟨c1,c2,c3⟩|⟨c1,c2,c3⟩)<;>simp only[au] at c1 c2 c3
   . rcases hp with ⟨i1,⟨_,_⟩,hp1⟩|hL1<;>rcases hq with ⟨i2,⟨_,_⟩,hq1⟩|hL2
     . have h1':=af Prod.snd hp1;have h2':=af Prod.snd hq1;dsimp only at h1' h2';omega
     . have:=aD (by omega) hL2;have h1':=af Prod.snd hp1;dsimp only at h1';omega
     . have:=aD (by omega) hL1;have h2':=af Prod.fst hq1;have h2'':=af Prod.snd hq1;dsimp only at h2' h2'';omega
     . have:=em t (N-2) W (by omega) p.1 hL1 q.1 hL2;omega
   . rcases hp with ⟨i1,⟨_,_⟩,hp1⟩|hL1<;>rcases hq with ⟨i2,⟨_,_⟩,hq1⟩|hL2
     . have h1':=af Prod.snd hp1;have h2':=af Prod.snd hq1;dsimp only at h1' h2';omega
     . have:=aD (by omega) hL2;have h1':=af Prod.fst hp1;have h1'':=af Prod.snd hp1;dsimp only at h1' h1'';omega
     . have:=aD (by omega) hL1;have h2':=af Prod.snd hq1;dsimp only at h2';omega
     . have:=em t (N-2) W (by omega) p.1 hL1 q.1 hL2;omega)
  (by
      rw[cM _ (fun _ _ h=>cN (al (aB h) (aC h))),card_attach]
      unfold eN
      have hdisj:Disjoint ((Icc 1 t).image (fun i=>(i,N-1))) (ap t (N-2) W):=dg.mpr fun p h1 h2=>by
        obtain⟨_,_,rfl⟩:=an h1
        have:=aD (by omega) h2;omega
      rw[card_union_of_disjoint hdisj,cM _ (fun _ _ h=>af Prod.fst h),Nat.card_Icc,dN t (N-2) W (by omega)]
      have:=bS W;omega)
lemma bt (t:ℕ) (A:1<=t) (W:List Bool) (d:Fin ((t-1+I W)+F W+5)×Fin ((t-1+I W)+F W+5)) :d∈(aU t A W).1↔ ((1<=d.1.val/\d.1.val<=t/\d.2.val=(t-1+I W)+F W+4)\/(d.1.val,d.2.val)∈ap t ((t-1+I W)+F W+3) W):=by
 simp only[aU,dd,bc,mem_attach,true_and,Subtype.exists,eN,bi,mem_Icc];constructor
 . rintro⟨p,(⟨i,hi,rfl⟩|hL),e⟩
   . left;have h1:=aB e;have h2:=aC e;dsimp only at h1 h2;omega
   . right;have h1:=aB e;have h2:=aC e;dsimp only at h1 h2;rw[←h1,←h2];exact hL
 . rintro (⟨h1,h2,h3⟩|hL)
   . exact⟨(d.1.val,d.2.val),ab ⟨d.1.val,⟨h1,h2⟩,al rfl (by omega)⟩,al (ad rfl) (ad rfl)⟩
   . exact⟨(d.1.val,d.2.val),ac hL,al (ad rfl) (ad rfl)⟩
def dW (t:ℕ) (ht:1<=t) (W:List Bool):Tri (I W+(t-1+F W)+5):=
 let hcast:(t-1+I (W.map (!·)))+F (W.map (!·))+5=I W+(t-1+F W)+5:=by rw[cc,b9];omega
 O hcast (db (aU t ht (W.map (!·))))
lemma gA {p q A e:ℕ} (E:A=q) (D:e=p) (C:A+e+5=p+q+5) :O C (db (av A e))=av p q:=by
 apply aV;intro d i;have B:=i;rw[aq,iy (by omega),bT] at i;rw[bT];refine⟨(O C _).2.1 d B,?_⟩;rcases i.2 with ⟨h1,h2⟩|⟨h1,h2⟩
 . right;simp only[cL] at h1 h2;have:=d.1.isLt;have:=d.2.isLt;omega
 . left;simp only[cL] at h1 h2;have:=d.1.isLt;have:=d.2.isLt;omega
lemma fN (t:ℕ) (Q:1<=t) (W:List Bool) (d:Fin (I W+(t-1+F W)+5)×Fin (I W+(t-1+F W)+5)) :d∈(dW t Q W).1↔ ((d.1.val=0/\I W+F W+3<=d.2.val/\d.2.val<=I W+(t-1+F W)+3)\/(d.1.val,d.2.val)∈ap 1 (I W+F W+3) W):=by
 have H:I (W.map (!·))=F W:=cc W;have E:F (W.map (!·))=I W:=b9 W;have U:(t-1+I (W.map (!·)))+F (W.map (!·))+5=I W+(t-1+F W)+5:=by omega
 unfold dW;rw[aq,iy (by omega),bt];simp only[cL,H,E];have hd1:=d.1.isLt;have T:=d.2.isLt;constructor
 . rintro (⟨h1,h2,h3⟩|hL)
   . left;omega
   . right;obtain⟨u',v',A,i⟩:=(a8 t _ (W.map (!·)) (by omega) _).mp hL;have hlen:u'.length<=W.length:=(by have:=af List.length A;simp at this;omega);let u:=W.take u'.length;let v:=W.drop u'.length;have hu':u'=u.map (!·):=by
      have e:=af (List.take u'.length) A;rw[List.take_left,←List.map_take] at e;exact e.symm
     have G:I u'=F u:=(by rw[hu',cc]);have N:F u'=I u:=(by rw[hu',b9]);have K:I W=I u+I v:=(by rw[←List.take_append_drop u'.length W,aX]);have L:F W=F u+F v:=(by rw[←List.take_append_drop u'.length W,aT]);rw[a8 1 _ W (by omega)];refine⟨u,v,(List.take_append_drop _ _).symm,?_⟩;have D:=af Prod.fst i;have C:=af Prod.snd i;dsimp only at D C;exact al (by omega) (by omega)
 . rintro (⟨h1,h2,h3⟩|hL)
   . left;omega
   . right;obtain⟨u,v,B,i⟩:=(a8 1 _ W (by omega) _).mp hL;rw[a8 t _ (W.map (!·)) (by omega)];refine⟨u.map (!·),v.map (!·),by rw[B,List.map_append],?_⟩
     have G:=cc u;have N:=b9 u;have K:I W=I u+I v:=(by rw[B,aX]);have L:F W=F u+F v:=(by rw[B,aT]);have D:=af Prod.fst i;have C:=af Prod.snd i;dsimp only at D C;exact al (by omega) (by omega)
lemma iH {p q B C:ℕ} (N:1<=p) (hp':B=p-1) (hq':C=q) (a b:Fin (p+q+5)) (ha:a.val=0) (hb:b.val=2) (G:a.val+2<=b.val) (H:(p+q+5)-(b.val-a.val)+1=B+C+5) :O H (aG a b G (av p q))=av B C:=by
 apply aV;intro d D;have K:=D;rw[aq] at D;obtain⟨E,i⟩:=ar D;obtain⟨e,he,A⟩:=an E;rw[bT] at he ⊢;refine⟨(O H _).2.1 d K,?_⟩;have h1:d.1.val=(if e.1.val<=0 then e.1.val else if e.1.val < 2 then 0 else e.1.val-1):=by have:=aB A;simp only[J,bm,ha,hb] at this;simpa using this.symm
 have h2:d.2.val=(if e.2.val<=0 then e.2.val else if e.2.val < 2 then 0 else e.2.val-1):=by have:=aC A;simp only[J,bm,ha,hb] at this;simpa using this.symm
 have L:=he.1.1;have hd1:=i.1;rcases he.2 with ⟨ha',hb'⟩|⟨ha',hb'⟩
 . left;exact⟨by split_ifs at h1<;>omega,by split_ifs at h2<;>omega⟩
 . right;exact⟨by split_ifs at h1<;>omega,by split_ifs at h2<;>omega⟩
lemma iI {p q B C:ℕ} (N:1<=q) (hp':B=p) (hq':C=q-1) (a b:Fin (p+q+5)) (ha:a.val=p+q+2) (hb:b.val=p+q+4) (G:a.val+2<=b.val) (H:(p+q+5)-(b.val-a.val)+1=B+C+5) :O H (aG a b G (av p q))=av B C:=by
 apply aV;intro d D;have K:=D;rw[aq] at D;obtain⟨E,i⟩:=ar D;obtain⟨e,he,A⟩:=an E;rw[bT] at he ⊢;refine⟨(O H _).2.1 d K,?_⟩;have h1:d.1.val=(if e.1.val<=p+q+2 then e.1.val else if e.1.val < p+q+4 then p+q+2 else e.1.val-1):=by
  have:=aB A;simp only[J,bm,ha,hb] at this
  rw[show p+q+4-(p+q+2)-1=1 by omega] at this;exact this.symm
 have h2:d.2.val=(if e.2.val<=p+q+2 then e.2.val else if e.2.val < p+q+4 then p+q+2 else e.2.val-1):=by
  have:=aC A;simp only[J,bm,ha,hb] at this
  rw[show p+q+4-(p+q+2)-1=1 by omega] at this;exact this.symm
 have L:=he.1.1;have he2:=e.2.isLt;have hd1:=i.1;rcases he.2 with ⟨ha',hb'⟩|⟨ha',hb'⟩
 . left;exact⟨by split_ifs at h1<;>omega,by split_ifs at h2<;>omega⟩
 . right;exact⟨by split_ifs at h1<;>omega,by split_ifs at h2<;>omega⟩
lemma fh {p q A i:ℕ} (E:p=A) (D:q=i) (B:p+q+5=A+i+5):O B (av p q)=av A i:=by
 apply aV;intro f e;have C:=e;rw[aq,bT] at e;rw[bT];refine⟨(O B _).2.1 f C,?_⟩;rcases e.2 with ⟨ha,hb⟩|⟨ha,hb⟩<;>dsimp only at ha hb
 . left;exact⟨ha,by omega⟩
 . right;exact⟨by omega,by omega⟩
lemma iJ {p q A B:ℕ} (H:1<=p) (hp':A=p-1) (hq':B=q) (E:p+q+5=(A+B+5)+1) (k:Fin (A+B+5)) (L:1<=k.val) (K:k.val<=p) :aN (A+B+5) k (O E (av p q))=av A B:=by
 apply aV;intro d G;obtain⟨C,i⟩:=ar G;obtain⟨e,he,rfl⟩:=an C;rw[aq,bT] at he;rw[bT];refine⟨i,?_⟩;have D:=he.1.1;dsimp only at D;simp only[J,aR];rcases he.2 with ⟨ha,hb⟩|⟨ha,hb⟩<;>dsimp only at ha hb
 . left;exact⟨by split_ifs<;>omega,by split_ifs<;>omega⟩
 . right;exact⟨by split_ifs<;>omega,by split_ifs<;>omega⟩
lemma kz {p q A B:ℕ} (K:1<=q) (hp':A=p) (hq':B=q-1) (E:p+q+5=(A+B+5)+1) (k:Fin (A+B+5)) (L:p+2<=k.val) (H:k.val<=p+q+1) :aN (A+B+5) k (O E (av p q))=av A B:=by
 apply aV;intro d G;obtain⟨C,i⟩:=ar G;obtain⟨e,he,rfl⟩:=an C;rw[aq,bT] at he;rw[bT];refine⟨i,?_⟩;have D:=he.1.1;dsimp only at D;simp only[J,aR];rcases he.2 with ⟨ha,hb⟩|⟨ha,hb⟩<;>dsimp only at ha hb
 . left;exact⟨by split_ifs<;>omega,by split_ifs<;>omega⟩
 . right;exact⟨by split_ifs<;>omega,by split_ifs<;>omega⟩
lemma iK {t:ℕ} (ht:1<=t) {W E v:List Bool} {a:Bool} (H:W=E++a::v) (hv:a=true->v=[]\/∃v0,v=true::v0) (T':Tri ((t-1+I W)+F W+5)) {e e':Fin ((t-1+I W)+F W+5)×Fin ((t-1+I W)+F W+5)} (V:T'.1=insert e' ((aU t ht W).1.erase e)) (B:e.1.val=t+I E+(if a=false then 1 else 0)) (A:e.2.val=(t-1+I W)+F W+3-F E-(if a=true then 1 else 0)) (b3:e'.1.val=(if a=false then e.1.val-1 else e.2.val-1)) (a6:e'.2.val=(if a=false then e.1.val+1 else e.2.val+1)) :(assoc ((t-1+I W)+F W+5)).dist (av (t-1+I W) (F W)) T'=(assoc ((t-1+I (E++v))+F (E++v)+5)).dist (av (t-1+I (E++v)) (F (E++v))) (aU t ht (E++v))+1:=by
 let p:=t-1+I W;let q:=F W;let N:=p+q+5;let W':=E++v;have hF':I W=I W'+(if a=false then 1 else 0):=by simp[W',H,aX];cases a<;>simp<;>omega
 have hT':F W=F W'+(if a=true then 1 else 0):=by simp[W',H,aT];cases a<;>simp<;>omega
 have D:p=t-1+I E+I v+(if a=false then 1 else 0):=by dsimp only[p];rw[H,aX];cases a<;>simp<;>omega
 have C:q=F E+F v+(if a=true then 1 else 0):=by dsimp only[q];rw[H,aT];cases a<;>simp<;>omega
 have U:N=((t-1+I W')+F W'+5)+1:=by dsimp only[N,p,q];cases a<;>simp at hF' hT'<;>omega
 let R1:=O U (av p q);let Z:=O U T';obtain⟨k,i⟩:∃k:Fin ((t-1+I W')+F W'+5),k.val=if a=false then e.1.val-1 else e.2.val-1:=⟨⟨if a=false then e.1.val-1 else e.2.val-1,by cases a<;>simp at B A hF' hT' D C ⊢<;>omega⟩,rfl⟩
 have Y:k.val+1 < (t-1+I W')+F W'+5:=by cases a<;>simp at i B A hF' hT' D C<;>omega
 have T:(⟨k.val,by omega⟩,⟨k.val+2,by omega⟩)∈Z.1:=by
  rw[aq];convert (by rw[V];exact cl _ _:e'∈T'.1) using 1;ext
  . dsimp only;rw[b3,i]
  . dsimp only;rw[a6,i];cases a<;>simp at B A ⊢<;>omega
 have K:(assoc (((t-1+I W')+F W'+5)+1)).dist R1 Z=(assoc ((t-1+I W')+F W'+5)).dist (aN ((t-1+I W')+F W'+5) k R1) (aN ((t-1+I W')+F W'+5) k Z)+1:=by
  cases a
  . simp only[Bool.false_eq_true,↓reduceIte] at i B A hF' hT' D C;let G:Fin (((t-1+I W')+F W'+5)+1)×Fin (((t-1+I W')+F W'+5)+1):=
     (⟨0,by omega⟩,⟨k.val+1,by omega⟩)
    refine (ei (by omega) k Y R1 Z T G ?_ ?_ (ci (by omega) _ _)).2
    . rw[aq,bT];exact⟨⟨by dsimp only[G];omega,by dsimp only[G];omega⟩,ab ⟨rfl,by dsimp only[G];omega⟩⟩
    . intro f L;rw[aq,bT] at L;have a7:=L.1.1;dsimp only at a7;constructor
      . rintro (h1|h2)
        . exfalso;rcases L.2 with ⟨ha',_⟩|⟨ha',_⟩<;>dsimp only at ha'<;>omega
        . rcases L.2 with ⟨ha',_⟩|⟨ha',hb'⟩<;>dsimp only at ha'
          . ext;exact ha';exact h2
          . exfalso;dsimp only at hb';omega
      . rintro rfl;right;rfl
  . simp only[Bool.true_eq_false,↓reduceIte] at i B A hF' hT' D C;let G:Fin (((t-1+I W')+F W'+5)+1)×Fin (((t-1+I W')+F W'+5)+1):=
     (⟨k.val+1,by omega⟩,⟨(t-1+I W')+F W'+5,by omega⟩)
    refine (ei (by omega) k Y R1 Z T G ?_ ?_ (ci (by omega) _ _)).2
    . rw[aq,bT];exact⟨⟨by dsimp only[G];omega,by dsimp only[G];omega⟩,ac ⟨by dsimp only[G];omega,by dsimp only[G];omega⟩⟩
    . intro f L;rw[aq,bT] at L;have a7:=L.1.1;dsimp only at a7;constructor
      . rintro (h1|h2)
        . rcases L.2 with ⟨ha',_⟩|⟨_,hb'⟩
          . exfalso;dsimp only at ha';omega
          . ext;exact h1;dsimp only[G] at hb' ⊢;omega
        . exfalso;rcases L.2 with ⟨_,hb'⟩|⟨_,hb'⟩<;>dsimp only at hb'<;>omega
      . rintro rfl;left;rfl
 have Q:aN ((t-1+I W')+F W'+5) k R1=av (t-1+I W') (F W'):=by
  cases a
  . simp only[Bool.false_eq_true,↓reduceIte] at i B hF' hT' D C;exact iJ (by dsimp only[p];omega) (by dsimp only[p];omega) (by dsimp only[q];omega) U k (by omega) (by dsimp only[p];omega)
  . simp only[Bool.true_eq_false,↓reduceIte] at i A hF' hT' D C;exact kz (by omega) (by dsimp only[p];omega) (by dsimp only[q];omega) U k (by omega) (by omega)
 have a4:aN ((t-1+I W')+F W'+5) k Z=aU t ht W':=by
  clear K Q T R1;apply aV;intro f L;obtain⟨bs,b4⟩:=ar L;obtain⟨g,hg,rfl⟩:=an bs;rw[aq,V,aQ,cr] at hg;rcases hg with hge'|⟨b7,b5⟩
  . exfalso;have h1:g.1.val=k.val:=(aB hge').trans (by rw[b3,i]);have h2:g.2.val=k.val+2:=(aC hge').trans (by rw[a6,i];cases a<;>simp at B A ⊢<;>omega);have hd1:=b4.1;simp only[J,aR] at hd1;split_ifs at hd1<;>omega
  . rw[bt] at b5 ⊢;rcases b5 with ⟨g1,g2,g3⟩|gL
    . left;dsimp only at g1 g2 g3;simp only[J,aR];cases a<;>(simp only[Bool.false_eq_true,Bool.true_eq_false,↓reduceIte] at i B A hF' hT' D C;split_ifs<;>omega)
    . right;obtain⟨s,r,c3,b6⟩:=(a8 t _ W (by omega) _).mp gL;have b0:g.1.val=t+I s:=af Prod.fst b6;have a5:g.2.val=(t-1+I W)+F W+3-F s:=af Prod.snd b6;have c0:=aD (by omega) gL;dsimp only at c0;rw[a8 t _ W' (by omega)];rcases ff (H.symm.trans c3) with ⟨m,rfl,_⟩|⟨m,rfl,hm⟩
      . refine⟨s,m++v,by simp[W',df],?_⟩
        have d1:I (s++m)=I s+I m:=aX s m;have d2:F (s++m)=F s+F m:=aT s m;cases a<;>(simp only[Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,add_zero] at i B A hF' hT' D C;exact al (by simp only[J,aR];rw[ao (by omega)];omega) (by simp only[J,aR];rw[aj (by omega)];omega))
      . cases m with
        | nil=>simp only[dP] at b0 a5;refine⟨E,v,rfl,?_⟩;cases a<;>(simp only[Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,add_zero] at i B A hF' hT' D C;exact al (by simp only[J,aR];rw[ao (by omega)];omega) (by simp only[J,aR];rw[aj (by omega)];omega))
        | cons c m1=>
         simp only[List.cons_append,ch] at hm;obtain⟨rfl,hm1⟩:=hm;cases m1 with
         | nil=>
          exfalso;apply b7;ext
          . dsimp only;simp[aX] at b0;cases a<;>simp at B b0 ⊢<;>omega
          . dsimp only;simp[aT] at a5;cases a<;>simp at A a5 ⊢<;>omega
         | cons X m2=>
          refine⟨E++X::m2,r,by simp[W',df,hm1],?_⟩
          cases a
          . simp only[Bool.false_eq_true,↓reduceIte,add_zero] at i B A hF' hT' D C;have c1:I (E++false::X::m2)=I (E++X::m2)+1:=(by simp[aX];omega);have d0:F (E++false::X::m2)=F (E++X::m2):=(by simp[aT]);have d3:I E+1<=I (E++false::X::m2):=(by simp[aX]);exact al (by simp only[J,aR];rw[aj (by omega)];omega) (by simp only[J,aR];rw[aj (by omega)];omega)
          . simp only[Bool.true_eq_false,↓reduceIte,add_zero] at i B A hF' hT' D C;have bz:X=true:=by
             rcases hv rfl with rfl|⟨v0,cs⟩
             . simp at hm1
             . rw[cs] at hm1;exact (List.cons.inj hm1).1.symm
            subst bz;have c1:I (E++true::true::m2)=I (E++true::m2):=(by simp[aX]);have d0:F (E++true::true::m2)=F (E++true::m2)+1:=(by simp[aT];omega);have d4:F E+2<=F (E++true::true::m2):=(by simp[aT]);exact al (by simp only[J,aR];rw[ao (by omega)];omega) (by simp only[J,aR];rw[ao (by omega)];omega)
 rw[Q,a4] at K;exact (bk U (av p q) T').symm.trans K
lemma iL {t:ℕ} (V:1<=t) {W i A:List Bool} {a b:Bool} (B:W=i++a::b::A) (D:a≠b) (T':Tri ((t-1+I W)+F W+5)) {e e':Fin ((t-1+I W)+F W+5)×Fin ((t-1+I W)+F W+5)} (K:T'.1=insert e' ((aU t V W).1.erase e)) (a4:e.1.val=t+I (i++[a])) (Y:e.2.val=(t-1+I W)+F W+3-F (i++[a])) (a6:e'.1.val=t+I (i++[b])) (a5:e'.2.val=(t-1+I W)+F W+3-F (i++[b])) :(assoc ((t-1+I W)+F W+5)).dist (av (t-1+I W) (F W)) T'=(assoc ((t-1+I (i++b::a::A))+F (i++b::a::A)+5)).dist (av (t-1+I (i++b::a::A)) (F (i++b::a::A))) (aU t V (i++b::a::A)):=by
 let p:=t-1+I W;let q:=F W;let N:=p+q+5;let W':=i++b::a::A;have hF':I W'=I W:=by cases a<;>cases b<;>simp[W',B,aX] at D ⊢<;>omega
 have hT':F W'=F W:=by cases a<;>cases b<;>simp[W',B,aT] at D ⊢<;>omega
 have hN':N=(t-1+I W')+F W'+5:=by dsimp only[N,p,q];omega
 have E:O hN' T'=aU t V W':=by
  apply aV;intro f hf;rw[aq,K,aQ,cr] at hf;rw[bt];rcases hf with H|⟨X,T⟩
  . right;rw[a8 t _ W' (by omega)];refine⟨i++[b],a::A,by simp[W'],?_⟩
    have h1:f.1.val=e'.1.val:=aB H;have h2:f.2.val=e'.2.val:=aC H;exact al (by omega) (by omega)
  . rw[bt] at T;rcases T with ⟨g1,g2,g3⟩|gL
    . left;dsimp only at g1 g2 g3;omega
    . right;rw[a8 t _ W' (by omega)];obtain⟨s,r,Z,Q⟩:=(a8 t _ W (by omega) _).mp gL;have C:f.1.val=t+I s:=af Prod.fst Q;have G:f.2.val=(t-1+I W)+F W+3-F s:=af Prod.snd Q;rcases ff (B.symm.trans Z) with ⟨m,rfl,_⟩|⟨m,rfl,hm⟩
      . refine⟨s,m++b::a::A,by simp[W',df],al C (by omega)⟩
      . cases m with
        | nil=>simp only[dP] at C G;refine⟨i,b::a::A,rfl,al C (by omega)⟩
        | cons c m1=>
         simp only[List.cons_append,ch] at hm;obtain⟨rfl,hm1⟩:=hm;cases m1 with
         | nil=>exfalso;apply X;ext<;>dsimp only<;>omega
         | cons c2 m2=>
          simp only[List.cons_append,ch] at hm1;obtain⟨rfl,rfl⟩:=hm1;refine⟨i++b::a::m2,r,by simp[W',df],al ?_ ?_⟩
          . cases a<;>cases b<;>simp[aX] at D C ⊢<;>omega
          . cases a<;>cases b<;>simp[aT] at D G ⊢<;>omega
 have L:O hN' (av p q)=av (t-1+I W') (F W'):=fh (by dsimp only[p];omega) (by dsimp only[q];omega) hN';have U:=bk hN' (av p q) T';rw[L,E] at U;exact U.symm
lemma kA {d t:ℕ} (E:1<=t) {W:List Bool} (ih:∀m < d,∀(t:ℕ) (E:1<=t) (W:List Bool),(assoc ((t-1+I W)+F W+5)).dist (av (t-1+I W) (F W)) (aU t E W)=m->W.length+t+1+aZ true W<=m) (T':Tri ((t-1+I W)+F W+5)) {e e':Fin ((t-1+I W)+F W+5)×Fin ((t-1+I W)+F W+5)} (d2:(aU t E W).1 \ T'.1={e}) (a7:T'.1 \ (aU t E W).1={e'}) (e2:Crosses e e') (f2:(assoc ((t-1+I W)+F W+5)).dist (av (t-1+I W) (F W)) T'+1=d) (h6:1<=e.1.val) (h0:e.1.val<=t) (h5:e.2.val=(t-1+I W)+F W+4) :W.length+t+1+aZ true W<=d:=by
 let p:=t-1+I W;let q:=F W;let N:=p+q+5;have B:T'.1=insert e' ((aU t E W).1.erase e):=fM d2 a7;have c1:∀a b:Fin N,(a.val,b.val)∈ap t (N-2) W->(a,b)≠e->cK (aU t E W) e a b:=fun a b hm hn=>ac ⟨(bt t E W _).mpr (ac hm),hn⟩;have G:∀i:ℕ,(h6:1<=i)->(h0:i<=t)->((⟨i,by dsimp only[N,p,q];omega⟩:Fin N),⟨N-1,by dsimp only[N,p,q];omega⟩)≠e->cK (aU t E W) e ⟨i,by omega⟩ ⟨N-1,by dsimp only[N,p,q];omega⟩:=fun i h1 h2 hn=>
  ac ⟨(bt t E W _).mpr (ab ⟨h1,h2,rfl⟩),hn⟩
 by_cases hh:e.1.val < t
 . have he':e'=(⟨e.1.val-1,by omega⟩,⟨e.1.val+1,by omega⟩):=by
    have c3:cK (aU t E W) e ⟨e.1.val-1,by omega⟩ e.2:=by
     by_cases h1:e.1.val=1
     . exact ab (ac ⟨by dsimp;omega,by omega⟩)
     . convert G (e.1.val-1) (by omega) (by omega)
        (by intro h;have:=aB h;dsimp only at this;omega) using 1
       exact ad (by dsimp only[N,p,q];omega)
    have hs3:cK (aU t E W) e ⟨e.1.val+1,by omega⟩ e.2:=by
     convert G (e.1.val+1) (by omega) (by omega) (by intro h;have:=aB h;dsimp only at this;omega) using 1
     exact ad (by dsimp only[N,p,q];omega)
    exact ec (a:=⟨e.1.val-1,by omega⟩) (b:=e.1) (c:=⟨e.1.val+1,by omega⟩) (d:=e.2) (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) (ab (ab (by dsimp;omega))) (ab (ab rfl)) hs3 c3 d2 a7 e2
   by_cases h1:e.1.val=1
   . have V:e'=(⟨0,by omega⟩,⟨2,by omega⟩):=by rw[he'];ext<;>simp[h1]
     have A:IsDiag N (⟨0,by omega⟩,⟨2,by omega⟩):=⟨by simp,by simp[N]⟩
     have bs:=dJ A (av p q) T' ((bT p q _).mpr ⟨A,ab ⟨rfl,by dsimp only[p];omega⟩⟩) (by rw[B,V];exact cl _ _)
     have h3:=eb rfl (bh (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ A.1 (av p q)) (bh (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ A.1 T')
     have hN':N-(2-0)+1=((t-1)-1+I W)+F W+5:=(by dsimp only[N,p,q];omega);have c0:O hN' (aG (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ A.1 (av p q))=av ((t-1)-1+I W) (F W):=iH (by dsimp only[p];omega) (by dsimp only[p];omega) rfl _ _ rfl rfl A.1 hN'
     have c2:O hN' (aG (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ A.1 T')=aU (t-1) (by omega) W:=by
      apply aV;intro f C;rw[aq] at C;obtain⟨a4,H⟩:=ar C;obtain⟨g,bz,Q⟩:=an a4;rw[B,aQ,cr] at bz;rcases bz with hge'|⟨a5,X⟩
      . exfalso;have h1':=H.1;have ha:(bA (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ A.1 g.1).val=0:=by rw[hge',V,bm];simp
        have hb:(bA (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ A.1 g.2).val=1:=by rw[hge',V,bm];simp
        have:=aB Q;have:=aC Q;simp only[J] at*;omega
      . have e0:f.1.val=(if g.1.val<=0 then g.1.val else if g.1.val < 2 then 0 else g.1.val-1):=by
         have:=aB Q;simp only[J,bm] at this;simpa using this.symm
        have e1:f.2.val=(if g.2.val<=0 then g.2.val else if g.2.val < 2 then 0 else g.2.val-1):=(by have:=aC Q;simp only[J,bm] at this;simpa using this.symm);rw[bt] at X ⊢;rcases X with ⟨g1,g2,g3⟩|gL
        . left;have d5:g.1.val≠1:=fun h=>a5 (al (ad (by omega)) (ad (by omega)));split_ifs at e0 e1<;>omega
        . right;obtain⟨s,r,b0,Z⟩:=(a8 t _ W (by omega) _).mp gL;have h4:=af Prod.fst Z;have f3:=af Prod.snd Z;rw[a8 (t-1) _ W (by omega)];refine⟨s,r,b0,al ?_ ?_⟩
          . dsimp only;split_ifs at e0<;>omega
          . dsimp only;split_ifs at e1<;>dsimp only[N,p,q] at*<;>omega
     have D:=bk hN' (aG (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ A.1 (av p q)) (aG (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ A.1 T')
     rw[c0,c2] at D;dsimp only at bs h3;rw[h3,zero_add] at bs;have hd':=ih (d-1) (by omega) (t-1) (by omega) W (by dsimp only[N,p,q] at bs D;omega);omega
   . have b3:N=(((t-1)-1+I W)+F W+5)+1:=by dsimp only[N,p,q];omega
     let R1:=O b3 (av p q);let T1:=O b3 T';let k:Fin (((t-1)-1+I W)+F W+5):=⟨e.1.val-1,by omega⟩
     have fc:k.val=e.1.val-1:=rfl;have d4:(⟨k.val,by omega⟩,⟨k.val+2,by omega⟩)∈T1.1:=by rw[aq];convert (by rw[B,he'];exact cl _ _:e'∈T'.1) using 1;rw[he'];ext<;>dsimp only<;>omega
     let L:Fin ((((t-1)-1+I W)+F W+5)+1)×Fin ((((t-1)-1+I W)+F W+5)+1):=
      (⟨0,by omega⟩,⟨k.val+1,by omega⟩)
     have e6:L∈R1.1:=(by rw[aq,bT];exact⟨⟨by dsimp only[L];omega,by dsimp only[L];omega⟩,ab ⟨rfl,by dsimp only[L,p];omega⟩⟩);have cs:∀f∈R1.1,(f.1.val=k.val+1\/f.2.val=k.val+1)↔f=L:=by
      intro f C;rw[aq,bT] at C;have h7:=C.1.1;dsimp only at h7;constructor
      . rintro (h1'|h2')
        . exfalso;rcases C.2 with ⟨ha,_⟩|⟨ha,_⟩<;>dsimp only at ha<;>dsimp only[p] at*<;>omega
        . rcases C.2 with ⟨ha,_⟩|⟨ha,hb⟩<;>dsimp only at ha
          . ext;exact ha;exact h2'
          . exfalso;dsimp only at hb;dsimp only[p] at*;omega
      . rintro rfl;right;rfl
     have f1:=(ei (by omega) k (by omega) R1 T1 d4 L e6 cs (ci (by omega) _ _)).2;have b4:aN (((t-1)-1+I W)+F W+5) k R1=av ((t-1)-1+I W) (F W):=iJ (by dsimp only[p];omega) (by dsimp only[p];omega) rfl b3 k (by omega) (by dsimp only[p];omega);have b6:aN (((t-1)-1+I W)+F W+5) k T1=aU (t-1) (by omega) W:=by
      apply aV;intro f C;obtain⟨a4,H⟩:=ar C;obtain⟨g,hg,rfl⟩:=an a4;rw[aq,B,aQ,cr] at hg;rcases hg with hge'|⟨a5,X⟩
      . exfalso;have h1':g.1.val=e.1.val-1:=by have:=aB hge';simpa[he'] using this
        have h2':g.2.val=e.1.val+1:=(by have:=aC hge';simpa[he'] using this);have hd1:=H.1;simp only[J,aR] at hd1;split_ifs at hd1<;>omega
      . rw[bt] at X ⊢;rcases X with ⟨g1,g2,g3⟩|gL
        . left;have d5:g.1.val≠e.1.val:=fun h=>a5 (al (ad (by omega)) (ad (by omega)));simp only[J,aR];split_ifs<;>dsimp only[p,q] at*<;>omega
        . right;obtain⟨s,r,b0,Z⟩:=(a8 t _ W (by omega) _).mp gL;have h4:=af Prod.fst Z;have f3:=af Prod.snd Z;have hd:F W=F s+F r:=(by rw[b0,aT]);rw[a8 (t-1) _ W (by omega)];refine⟨s,r,b0,?_⟩;ext<;>simp only[J,aR]<;>split_ifs<;>dsimp only[p,q] at*<;>omega
     rw[b4,b6] at f1;have D:(assoc N).dist (av p q) T'=(assoc _).dist R1 T1:=(bk b3 _ _).symm;have hd':=ih ((assoc _).dist (av ((t-1)-1+I W) (F W)) (aU (t-1) (by omega) W)) (by dsimp only[N,p,q] at D;omega) (t-1) (by omega) W rfl;dsimp only[N,p,q] at D;omega
 . have g0:e.1.val=t:=by omega
   have he':e'=(⟨t-1,by omega⟩,⟨N-2,by omega⟩):=by
    have c3:cK (aU t E W) e ⟨t-1,by omega⟩ e.2:=by
     by_cases ht1:t=1
     . exact ab (ac ⟨by dsimp;omega,by omega⟩)
     . convert G (t-1) (by omega) (by omega)
        (by intro h;have:=aB h;dsimp only at this;omega) using 1
       exact ad (by dsimp only[N,p,q];omega)
    exact ec (a:=⟨t-1,by omega⟩) (b:=e.1) (c:=⟨N-2,by omega⟩) (d:=e.2) (by dsimp;omega) (by dsimp only[N,p,q];omega) (by dsimp;omega) (ab (ab (by dsimp;omega))) (c1 _ _ (by convert cG t (N-2) W using 1;exact al g0 rfl)
      (by intro h;have:=aC h;dsimp only at this;omega))
     (ab (ab (by dsimp;omega))) c3 d2 a7 e2
   by_cases ht1:t=1
   . have U:N=I W+(1-1+F W)+5:=by dsimp only[N,p,q];omega
     have d3:O U T'=dW 1 aw W:=by
      apply aV;intro f C;rw[aq,B,aQ,cr] at C;rw[fN];rcases C with K|⟨a6,Y⟩
      . left;have h1:=aB K;have h2:=aC K;simp only[he',ht1,N,p,q] at h1 h2;omega
      . rw[bt] at Y;rcases Y with ⟨g1,g2,g3⟩|gL
        . exfalso;dsimp only at g1 g2 g3;apply a6;ext<;>dsimp only<;>omega
        . right;simpa[ht1,N,p,q] using gL
     have e4:O U (av p q)=av (I W) (1-1+F W):=fh (by dsimp only[p];omega) (by dsimp only[q];omega) U;have T:(1-1+I (W.map (!·)))+F (W.map (!·))+5=I W+(1-1+F W)+5:=(by rw[cc,b9];omega);have b7:(assoc _).dist (av (1-1+I (W.map (!·))) (F (W.map (!·)))) (aU 1 aw (W.map (!·)))=(assoc N).dist (av p q) T':=(by have h1:=bk U (av p q) T';rw[e4,d3] at h1;have h2:=gy (av (1-1+I (W.map (!·))) (F (W.map (!·)))) (aU 1 aw (W.map (!·)));have h3:=bk T (db (av (1-1+I (W.map (!·))) (F (W.map (!·))))) (db (aU 1 aw (W.map (!·))));have d1:O T (db (av (1-1+I (W.map (!·))) (F (W.map (!·)))))=av (I W) (1-1+F W):=gA (by rw[cc]) (by rw[b9]) T;rw[d1] at h3;change (assoc _).dist (av (I W) (1-1+F W)) (dW 1 aw W)=_ at h3;rw[←h1,h3,h2]);have hd':=ih (d-1) (by omega) 1 aw (W.map (!·)) (by dsimp only[N,p,q] at b7;omega);have d6:aZ true (W.map (!·))=aZ false W:=(by have:=fa false W;simpa using this);have hc:=(eJ W).2;rw[List.length_map,d6] at hd';omega
   . have hN':N=((t-1)-1+I (false::W))+F (false::W)+5:=by dsimp only[N,p,q];simp;omega
     have b5:O hN' T'=aU (t-1) (by omega) (false::W):=by
      apply aV;intro f C;rw[aq,B,aQ,cr] at C;rw[bt];rcases C with K|⟨a6,Y⟩
      . right;have h1:=aB K;have h2:=aC K;simp only[he',N,p,q] at h1 h2;convert cG (t-1) _ (false::W) using 1;ext<;>simp<;>omega
      . rw[bt] at Y;rcases Y with ⟨g1,g2,g3⟩|gL
        . left;dsimp only at g1 g2 g3;have hne':f.1.val≠t:=fun h=>a6 (al (ad (by dsimp;omega)) (ad (by dsimp;omega)));simp only[cb,bW];omega
        . right;rw[ap];apply ca;have e3:t-1+1=t:=(by omega);have e5:(t-1-1+I (false::W))+F (false::W)+3=(t-1+I W)+F W+3:=(by simp;omega);rw[e3,e5];exact gL
     have d0:O hN' (av p q)=av ((t-1)-1+I (false::W)) (F (false::W)):=fh (by dsimp only[p];simp;omega) (by dsimp only[q];simp) hN';have D:=bk hN' (av p q) T';rw[d0,b5] at D;have hd':=ih (d-1) (by omega) (t-1) (by omega) (false::W) (by dsimp only[N,p,q] at D;omega);have h8:aZ true (false::W)=1+S W:=(by simpa using eI true W);have he:=ie true W;rw[bY,h8] at hd';omega
lemma kB (t:ℕ) (H:1<=t) (W:List Bool) :W.length+t+1+aZ true W<=(assoc ((t-1+I W)+F W+5)).dist (av (t-1+I W) (F W)) (aU t H W):=by
 suffices ∀d:ℕ,∀(t:ℕ) (H:1<=t) (W:List Bool),(assoc ((t-1+I W)+F W+5)).dist (av (t-1+I W) (F W)) (aU t H W)=d->W.length+t+1+aZ true W<=d from this _ t H W rfl
 intro d;induction d using Nat.strongRecOn with
 | ind d ih=>
  intro t H W hd;let p:=t-1+I W;let q:=F W;let N:=p+q+5;have b5:∀e∈(aU t H W).1,e∉(av p q).1:=fun e c0 e5=>by
   rw[bt] at c0;rw[bT] at e5;have he1:1<=e.1.val/\e.1.val<=p+1:=by
    rcases c0 with ⟨h1,h2,_⟩|hL
    . dsimp only[p];omega
    . have:=aD (by omega) hL;dsimp only[p];omega
   rcases e5.2 with ⟨ha,_⟩|⟨ha,_⟩<;>omega
  cases hW:W with
  | nil=>subst hW;have e6:=iu (by omega) (av p q) (aU t H []);have hh:(aU t H []).1 \ (av p q).1=(aU t H []).1:=sdiff_eq_self_iff_disjoint.mpr (dg.mpr b5);have hc:=cV (by omega) (aU t H []);rw[hh,hc] at e6;dsimp only[p,q] at e6 hd;simp only[List.length_nil,aZ,dM,dF] at*;omega
  | cons x0 G=>
   rw[←hW];have h6:av p q≠aU t H W:=by
    intro hg;have h1:(⟨t,by omega⟩,⟨N-1,by dsimp only[N,p,q];omega⟩)∈(aU t H W).1:=(bt t H W _).mpr (ab ⟨H,aw,rfl⟩)
    exact b5 _ h1 (hg▸h1)
   obtain⟨T',hadj,e1⟩:=iv (by omega) h6;obtain⟨e,e',Y,U,b3⟩:=eC (by omega) hadj;have c0:e∈(aU t H W).1:=(cq (Y▸ct e)).1;have Q:T'.1=insert e' ((aU t H W).1.erase e):=fM Y U;have E:∀a b:Fin N,(a.val,b.val)∈ap t (N-2) W->(a,b)≠e->cK (aU t H W) e a b:=fun a b hm hn=>ac ⟨(bt t H W _).mpr (ac hm),hn⟩;have bs:∀i:ℕ,(f2:1<=i)->(e4:i<=t)->((⟨i,by dsimp only[N,p,q];omega⟩:Fin N),⟨N-1,by dsimp only[N,p,q];omega⟩)≠e->cK (aU t H W) e ⟨i,by omega⟩ ⟨N-1,by dsimp only[N,p,q];omega⟩:=fun i h1 h2 hn=>
    ac ⟨(bt t H W _).mpr (ab ⟨h1,h2,rfl⟩),hn⟩
   have K:(assoc N).dist (av p q) T'+1=d:=(by dsimp only[p,q,N] at e1 ⊢;omega);rw[bt] at c0;rcases c0 with ⟨f2,e4,d6⟩|hL
   . exact kA H ih T' Y U b3 K f2 e4 d6
   . obtain⟨u,v,f3,c3⟩:=(a8 t (N-2) W (by omega) _).mp hL;cases u with
     | nil=>
      have he1:e.1.val=t:=(by have:=af Prod.fst c3;simp at this;exact this);have he2:e.2.val=N-2:=(by have:=af Prod.snd c3;simp at this;exact this);have hk:v=x0::G:=(by simpa[hW] using f3.symm);cases x0 with
      | true=>
       have h8:I W=I G:=(by rw[hW];simp);have hi:F W=F G+1:=(by rw[hW];simp);have he':e'=(⟨N-3,by omega⟩,⟨N-1,by omega⟩):=ev (a:=e.1) (b:=⟨N-3,by omega⟩) (c:=e.2) (d:=⟨N-1,by omega⟩) (by dsimp only[N,p,q];omega) (by dsimp;omega) (by dsimp;omega) (E _ _ (by
             convert (a8 t (N-2) W (by omega) _).mpr ⟨[true],G,by simpa using hW,rfl⟩ using 1
             exact al (by simp[he1]) (by simp;omega))
             (by intro h;have:=aC h;dsimp only at this;omega))
         (ab (ab (by dsimp;omega))) (ab (ab (by dsimp;omega)))
         (by convert bs t H aw (by intro h;have:=aC h;dsimp only at this;omega) using 1
             exact ad he1)
         Y U b3
       have X:IsDiag N (⟨N-3,by omega⟩,⟨N-1,by omega⟩):=⟨by dsimp only[N];omega,by dsimp only[N];omega⟩
       have e3:=dJ X (av p q) T' ((bT p q _).mpr ⟨X,ac ⟨by dsimp only[N,p,q];omega,by dsimp only[N];omega⟩⟩) (by rw[Q,he'];exact cl _ _)
       have h3:=eb (by dsimp only[N];omega) (bh (⟨N-3,by omega⟩:Fin N) ⟨N-1,by omega⟩ X.1 (av p q)) (bh (⟨N-3,by omega⟩:Fin N) ⟨N-1,by omega⟩ X.1 T')
       have hN':N-((N-1)-(N-3))+1=(t-1+I G)+F G+5:=(by dsimp only[N,p,q];omega);have d3:O hN' (aG (⟨N-3,by omega⟩:Fin N) ⟨N-1,by omega⟩ X.1 (av p q))=av (t-1+I G) (F G):=iI (by dsimp only[q];omega) (by dsimp only[p];omega) (by dsimp only[q];omega) _ _ (by dsimp only[N];omega) (by dsimp only[N];omega) X.1 hN'
       have d5:O hN' (aG (⟨N-3,by omega⟩:Fin N) ⟨N-1,by omega⟩ X.1 T')=aU t H G:=by
        apply aV;intro f hf;rw[aq] at hf;obtain⟨fc,d2⟩:=ar hf;obtain⟨g,d1,b6⟩:=an fc;rw[Q,aQ,cr] at d1;rcases d1 with hge'|⟨h0,e2⟩
        . exfalso;have h1':=d2.1;have ha:(bA (⟨N-3,by omega⟩:Fin N) ⟨N-1,by omega⟩ X.1 g.1).val=N-3:=by rw[hge',he',bm];simp
          have hb:(bA (⟨N-3,by omega⟩:Fin N) ⟨N-1,by omega⟩ X.1 g.2).val=N-2:=by rw[hge',he',bm];dsimp only[N];split_ifs<;>omega
          have:=aB b6;have:=aC b6;simp only[J] at*;omega
        . have c1:f.1.val=(if g.1.val<=N-3 then g.1.val else if g.1.val < N-1 then N-3 else g.1.val-1):=by
           have:=aB b6;simp only[J,bm] at this;dsimp only[N] at this ⊢
           rw[show p+q+5-1-(p+q+5-3)-1=1 by omega] at this;exact this.symm
          have c2:f.2.val=(if g.2.val<=N-3 then g.2.val else if g.2.val < N-1 then N-3 else g.2.val-1):=by
           have:=aC b6;simp only[J,bm] at this;dsimp only[N] at this ⊢
           rw[show p+q+5-1-(p+q+5-3)-1=1 by omega] at this;exact this.symm
          rw[bt] at e2 ⊢;rcases e2 with ⟨g1,g2,g3⟩|gL
          . left;dsimp only[N,p,q] at c1 c2;split_ifs at c1 c2<;>omega
          . right;have d0:ap t (t-1+I W+F W+3) W=ap t (t-1+I (true::G)+F (true::G)+3) (true::G):=(by rw[hW]);rw[d0,ap,aQ] at gL;rcases gL with h1'|hrest
            . exfalso;apply h0;ext
              . exact (af Prod.fst h1').trans he1.symm
              . have h2':=af Prod.snd h1';simp only[cf,bP] at h2';dsimp only[N,p,q] at he2;omega
            . have hb:=aD (by simp;omega) hrest;simp only[cf,bP] at hb;have hf1':f.1.val=g.1.val:=by dsimp only[N,p,q] at c1;split_ifs at c1<;>omega
              have hf2':f.2.val=g.2.val:=by dsimp only[N,p,q] at c2;split_ifs at c2<;>omega
              rw[hf1',hf2'];have hy:(t-1+I (true::G))+F (true::G)+3-1=(t-1+I G)+F G+3:=(by simp;omega);rwa[hy] at hrest
       have bz:=bk hN' (aG (⟨N-3,by omega⟩:Fin N) ⟨N-1,by omega⟩ X.1 (av p q)) (aG (⟨N-3,by omega⟩:Fin N) ⟨N-1,by omega⟩ X.1 T')
       rw[d3,d5] at bz;dsimp only at e3 h3;rw[h3,zero_add] at e3;have hd':=ih (d-1) (by omega) t H G (by omega);rw[hW,bY,e9];omega
      | false=>
       have h8:I W=I G+1:=(by rw[hW];simp);have hi:F W=F G:=(by rw[hW];simp);have he':e'=(⟨t+1,by omega⟩,⟨N-1,by omega⟩):=ev (a:=e.1) (b:=⟨t+1,by omega⟩) (c:=e.2) (d:=⟨N-1,by omega⟩) (by dsimp;omega) (by dsimp only[N,p,q];omega) (by dsimp;omega) (ab (ab (by dsimp;omega))) (E _ _ (by
             convert (a8 t (N-2) W (by omega) _).mpr ⟨[false],G,by simpa using hW,rfl⟩ using 1
             exact al (by simp) (by simp[he2]))
             (by intro h;have:=aB h;dsimp only at this;omega))
         (ab (ab (by dsimp;omega)))
         (by convert bs t H aw (by intro h;have:=aC h;dsimp only at this;omega) using 1
             exact ad he1)
         Y U b3
       have hN':N=((t+1)-1+I G)+F G+5:=(by dsimp only[N,p,q];omega);have cs:O hN' T'=aU (t+1) (by omega) G:=by
        apply aV;intro f hf;rw[aq,Q,aQ,cr] at hf;rw[bt];rcases hf with d4|⟨h5,f1⟩
        . left;have h1:=aB d4;have h2:=aC d4;simp only[he',N,p,q] at h1 h2;omega
        . rw[bt] at f1;rcases f1 with ⟨g1,g2,g3⟩|gL
          . left;dsimp only at g1 g2 g3;omega
          . right;have d0:ap t (t-1+I W+F W+3) W=ap t (t-1+I (false::G)+F (false::G)+3) (false::G):=(by rw[hW]);rw[d0,ap,aQ] at gL;rcases gL with h1'|hrest
            . exfalso;apply h5;ext
              . exact (af Prod.fst h1').trans he1.symm
              . have h2':=af Prod.snd h1';simp only[cb,bW] at h2';dsimp only[N,p,q] at he2;dsimp;omega
            . have hy:(t-1+I (false::G))+F (false::G)+3=(t+1-1+I G)+F G+3:=by simp;omega
              rwa[hy] at hrest
       have e0:O hN' (av p q)=av ((t+1)-1+I G) (F G):=fh (by dsimp only[p];omega) (by dsimp only[q];omega) hN';have bz:=bk hN' (av p q) T';rw[e0,cs] at bz;have hd':=ih (d-1) (by omega) (t+1) (by omega) G (by omega);have hj:aZ true (false::G)=1+S G:=(by simpa using eI true G);have hl:=fH true G;rw[hW,bY,hj];omega
     | cons u0 g0=>
      obtain⟨D,a,b7⟩:=gz (u0::g0) (by simp);have C:W=D++a::v:=(by rw[f3,b7];simp);have a5:p=t-1+I D+I (a::v):=(by dsimp only[p];rw[C,aX];omega);have Z:q=F D+F (a::v):=(by dsimp only[q];rw[C,aT]);have T:e.1.val=t+I D+(if a=false then 1 else 0):=by have:=af Prod.fst c3;rw[b7,aX] at this;cases a<;>simp at this ⊢<;>omega
      have L:e.2.val=N-2-F D-(if a=true then 1 else 0):=by have:=af Prod.snd c3;rw[b7,aT] at this;cases a<;>simp at this ⊢<;>omega
      have a4:(t+I D,N-2-F D)∈ap t (N-2) W:=(by rw[a8 t (N-2) W (by omega)];exact⟨D,a::v,C,rfl⟩);have b0:e.1.val+1 < N:=(by have:=aD (by omega) hL;dsimp only[N,p,q];omega);have a6:a=false->e'=(⟨e.1.val-1,by omega⟩,⟨e.1.val+1,b0⟩)->W.length+t+1+aZ true W<=d:=fun ha he'=>by
       subst ha;have h4:=iK H C (fun h=>be h (by decide)) T' Q (by simp at T;simp;omega) (by dsimp only[N,p,q] at L;simp at L;simp;omega) (by rw[he'];simp) (by rw[he'];simp);have hd':=ih ((assoc _).dist (av (t-1+I (D++v)) (F (D++v))) (aU t H (D++v))) (by dsimp only[N,p,q] at K;omega) t H (D++v) rfl;have he:=fb true D false v;have V:W.length=(D++v).length+1:=(by simp[C];omega);dsimp only[N,p,q] at K;rw[C] at V ⊢;omega
      have a7:a=true->(v=[]\/∃v0,v=true::v0)->e'=(⟨e.2.val-1,by omega⟩,⟨e.2.val+1,by omega⟩)->W.length+t+1+aZ true W<=d:=fun ha hv he'=>by
       subst ha;have h4:=iK H C (fun _=>hv) T' Q (by simp at T;simp;omega) (by dsimp only[N,p,q] at L;simp at L;simp;omega) (by rw[he'];simp) (by rw[he'];simp);have hd':=ih ((assoc _).dist (av (t-1+I (D++v)) (F (D++v))) (aU t H (D++v))) (by dsimp only[N,p,q] at K;omega) t H (D++v) rfl;have he:=fb true D true v;have V:W.length=(D++v).length+1:=(by simp[C];omega);dsimp only[N,p,q] at K;rw[C] at V ⊢;omega
      cases v with
      | nil=>
       cases a with
       | false=>
        simp only[cb,bW,dM,dF] at a5 Z;have B:e.1.val=t+I D+1:=(by simp at T;omega);have A:e.2.val=N-2-F D:=(by simp at L;omega);have he':e'=(⟨e.1.val-1,by omega⟩,⟨e.1.val+1,b0⟩):=ec (a:=⟨e.1.val-1,by omega⟩) (b:=e.1) (c:=⟨e.1.val+1,b0⟩) (d:=e.2) (by dsimp;omega) (by dsimp;omega) (by dsimp only[N];omega) (ab (ab (by dsimp;omega))) (ab (ab rfl)) (ab (ab (by dsimp only[N];omega))) (E _ _ (by convert a4 using 1;ext<;>simp[B,A]<;>omega)
           (by intro h;have:=aB h;dsimp only at this;omega))
          Y U b3
        exact a6 rfl he'
       | true=>
        simp only[cf,bP,dM,dF] at a5 Z;have B:e.1.val=t+I D:=(by simp at T;omega);have A:e.2.val=N-2-F D-1:=(by simp at L;omega);have he':e'=(⟨e.2.val-1,by omega⟩,⟨e.2.val+1,by omega⟩):=ev (a:=e.1) (b:=⟨e.2.val-1,by omega⟩) (c:=e.2) (d:=⟨e.2.val+1,by omega⟩) (by dsimp only[N];omega) (by dsimp only[N];omega) (by dsimp;omega) (ab (ab (by dsimp only[N];omega))) (ab (ab (by dsimp only[N];omega))) (ab (ab rfl)) (E _ _ (by convert a4 using 1;ext<;>simp[B,A]<;>omega)
           (by intro h;have:=aC h;dsimp only at this;omega))
          Y U b3
        exact a7 rfl (ab rfl) he'
      | cons b v0=>
       have b4:(t+I (D++[a,b]),N-2-F (D++[a,b]))∈ap t (N-2) W:=(by rw[a8 t (N-2) W (by omega)];exact⟨D++[a,b],v0,by rw[C];simp,rfl⟩);cases a<;>cases b
       . simp only[cb,bW] at a5 Z;have B:e.1.val=t+I D+1:=(by simp at T;omega);have A:e.2.val=N-2-F D:=(by simp at L;omega);have he':e'=(⟨e.1.val-1,by omega⟩,⟨e.1.val+1,b0⟩):=ec (a:=⟨e.1.val-1,by omega⟩) (b:=e.1) (c:=⟨e.1.val+1,b0⟩) (d:=e.2) (by dsimp;omega) (by dsimp;omega) (by dsimp only[N];omega) (ab (ab (by dsimp;omega))) (ab (ab rfl)) (E _ _ (by convert b4 using 1;ext<;>simp[aX,aT,B,A]<;>omega)
            (by intro h;have:=aB h;dsimp only at this;omega))
           (E _ _ (by convert a4 using 1;ext<;>simp[B,A]<;>omega) (by intro h;have:=aB h;dsimp only at this;omega))
           Y U b3
         exact a6 rfl he'
       . simp only[cb,bW,cf,bP] at a5 Z;have B:e.1.val=t+I D+1:=(by simp at T;omega);have A:e.2.val=N-2-F D:=(by simp at L;omega);have he':e'=(⟨e.1.val-1,by omega⟩,⟨e.2.val-1,by omega⟩):=ec (a:=⟨e.1.val-1,by omega⟩) (b:=e.1) (c:=⟨e.2.val-1,by omega⟩) (d:=e.2) (by dsimp;omega) (by dsimp only[N];omega) (by dsimp only[N];omega) (ab (ab (by dsimp;omega))) (E _ _ (by convert b4 using 1;ext<;>simp[aX,aT,B,A]<;>omega)
            (by intro h;have:=aC h;dsimp only at this;omega))
           (ab (ab (by dsimp only[N];omega)))
           (E _ _ (by convert a4 using 1;ext<;>simp[B,A]<;>omega) (by intro h;have:=aB h;dsimp only at this;omega))
           Y U b3
         have bz:=iL H C (by decide) T' Q (by simp[aX];omega) (by dsimp only[N,p,q] at A;simp[aT];omega) (by rw[he'];dsimp only;simp[aX];omega) (by rw[he'];dsimp only[N,p,q] at A ⊢;simp[aT];omega);have hd':=ih (d-1) (by omega) t H (D++true::false::v0) (by dsimp only[N,p,q] at K;omega);have h7:=fd true D false true v0;have V:W.length=(D++true::false::v0).length:=(by simp[C]);rw[C] at V ⊢;omega
       . simp only[cb,bW,cf,bP] at a5 Z;have B:e.1.val=t+I D:=(by simp at T;omega);have A:e.2.val=N-2-F D-1:=(by simp at L;omega);have he':e'=(⟨e.1.val+1,by omega⟩,⟨e.2.val+1,by omega⟩):=ev (a:=e.1) (b:=⟨e.1.val+1,by omega⟩) (c:=e.2) (d:=⟨e.2.val+1,by omega⟩) (by dsimp;omega) (by dsimp only[N];omega) (by dsimp;omega) (ab (ab rfl)) (E _ _ (by convert b4 using 1;ext<;>simp[aX,aT,B,A]<;>omega)
            (by intro h;have:=aB h;dsimp only at this;omega))
           (ab (ab rfl))
           (E _ _ (by convert a4 using 1;ext<;>simp[B,A]<;>omega) (by intro h;have:=aC h;dsimp only at this;omega))
           Y U b3
         have bz:=iL H C (by decide) T' Q (by simp[aX];omega) (by dsimp only[N,p,q] at A;simp[aT];omega) (by rw[he'];dsimp only;simp[aX];omega) (by rw[he'];dsimp only[N,p,q] at A ⊢;simp[aT];omega);have hd':=ih (d-1) (by omega) t H (D++false::true::v0) (by dsimp only[N,p,q] at K;omega);have h7:=fd true D true false v0;have V:W.length=(D++false::true::v0).length:=(by simp[C]);rw[C] at V ⊢;omega
       . simp only[cf,bP] at a5 Z;have B:e.1.val=t+I D:=(by simp at T;omega);have A:e.2.val=N-2-F D-1:=(by simp at L;omega);have he':e'=(⟨e.2.val-1,by omega⟩,⟨e.2.val+1,by omega⟩):=ev (a:=e.1) (b:=⟨e.2.val-1,by omega⟩) (c:=e.2) (d:=⟨e.2.val+1,by omega⟩) (by dsimp only[N];omega) (by dsimp only[N];omega) (by dsimp;omega) (E _ _ (by convert b4 using 1;ext<;>simp[aX,aT,B,A]<;>omega)
            (by intro h;have:=aC h;dsimp only at this;omega))
           (ab (ab (by dsimp only[N];omega))) (ab (ab rfl))
           (E _ _ (by convert a4 using 1;ext<;>simp[B,A]<;>omega) (by intro h;have:=aC h;dsimp only at this;omega))
           Y U b3
         exact a7 rfl (ac ⟨v0,rfl⟩) he'
lemma iM (t:ℕ) (i:1<=t) (W:List Bool) :W.length+t+1+aZ false W<=(assoc (I W+(t-1+F W)+5)).dist (av (I W) (t-1+F W)) (dW t i W):=by
 have e:(t-1+I (W.map (!·)))+F (W.map (!·))+5=I W+(t-1+F W)+5:=by rw[cc,b9];omega
 have hR:O e (db (av (t-1+I (W.map (!·))) (F (W.map (!·)))))=av (I W) (t-1+F W):=gA (by rw[cc]) (by rw[b9]) e;have B:=bk e (db (av (t-1+I (W.map (!·))) (F (W.map (!·))))) (db (aU t i (W.map (!·))));rw[hR] at B;change (assoc _).dist (av (I W) (t-1+F W)) (dW t i W)=_ at B;rw[B,gy];have A:=kB t i (W.map (!·));have C:aZ true (W.map (!·))=aZ false W:=by simpa using fa false W
 rw[List.length_map,C] at A;exact A
lemma kC (t:ℕ) (Z:1<=t) (W:List Bool) :(assoc ((t-1+I W)+F W+5)).dist (av (t-1+I W) (F W)) (aU t Z W)<=(t-1)+(assoc ((1-1+I W)+F W+5)).dist (av (1-1+I W) (F W)) (aU 1 aw W):=by
 induction t with
 | zero=>omega
 | succ t U=>
  by_cases T:t=0
  . subst T;simp
  . let p:=(t+1)-1+I W;let q:=F W;let N:=p+q+5;have hN':N-(2-0)+1=(t-1+I W)+F W+5:=(by dsimp only[N,p,q];omega);have i:IsDiag N (⟨0,by omega⟩,⟨2,by omega⟩):=⟨by simp,by simp[N]⟩
    let T':Tri N:=a9 i (br (2-0+1) (by omega)) (O hN'.symm (aU t (by omega) W));have hadj:(assoc N).Adj (aU (t+1) (by omega) W) T':=by
     refine dH (by omega) (d:=(⟨1,by omega⟩,⟨N-1,by omega⟩)) ((bt (t+1) _ W _).mpr (ab ⟨aw,by omega,by dsimp only[N,p,q];omega⟩)) ?_ ?_
     . intro Q;simp only[T',a9,aQ,bi,bc] at Q;rcases Q with h1|(⟨_,D,_⟩|⟨_,_,h2⟩)
       . have:=aB h1;simp at this
       . have:=cV (by omega) (br (2-0+1) (by omega));have he:(br (2-0+1) (by omega)).1=∅:=dh.mp (by omega);rw[he] at D;exact bE _ D
       . have:=aB h2;simp only[J,bv] at this;split_ifs at this<;>omega
     . intro e he L;rw[bt] at he;have he1:2<=e.1.val/\2<=e.2.val:=by
        rcases he with ⟨V,Y,X⟩|gL
        . have:e.1.val≠1:=fun h=>L (al (ad h) (ad (by dsimp only[N,p,q];omega)))
          omega
        . have:=aD (by omega) gL;omega
       let x:Fin (N-(2-0)+1)×Fin (N-(2-0)+1):=(⟨e.1.val-1,by omega⟩,⟨e.2.val-1,by omega⟩)
       have D:x∈(O hN'.symm (aU t (by omega) W)).1:=by
        rw[aq,bt];rcases he with ⟨V,Y,X⟩|gL
        . left;dsimp only[x,N,p,q] at*;omega
        . right;obtain⟨s,r,K,G⟩:=(a8 (t+1) _ W (by omega) _).mp gL;rw[a8 t _ W (by omega)];refine⟨s,r,K,al ?_ ?_⟩
          . dsimp only[x];have:=af Prod.fst G;omega
          . dsimp only[x];have:=af Prod.snd G;omega
       refine ca (bR _ (aL ⟨x,D,?_⟩));ext<;>(simp only[J,bv,x];split_ifs<;>omega)
    have A:=dJ i (av p q) T' ((bT p q _).mpr ⟨i,ab ⟨rfl,by dsimp only[p];omega⟩⟩) (cl _ _)
    have h3:=eb rfl (bh (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ i.1 (av p q)) (bh (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ i.1 T')
    have C:O hN' (aG (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ i.1 (av p q))=av (t-1+I W) (F W):=iH (by dsimp only[p];omega) (by dsimp only[p];omega) rfl _ _ rfl rfl i.1 hN'
    have B:O hN' (aG (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ i.1 T')=aU t (by omega) W:=by dsimp only[T'];rw[ej i,ba,ce]
    have E:=bk hN' (aG (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ i.1 (av p q)) (aG (⟨0,by omega⟩:Fin N) ⟨2,by omega⟩ i.1 T')
    rw[C,B] at E;dsimp only at A h3;rw[h3,zero_add] at A;have H:=ea (by omega) (R:=av p q) hadj;have a4:=U (by omega);dsimp only[N,p,q] at H A E;omega
lemma iN (t:ℕ) (A:1<=t) (W':List Bool) :(assoc ((t-1+I (true::W'))+F (true::W')+5)).dist (av (t-1+I (true::W')) (F (true::W'))) (aU t A (true::W'))<=(assoc ((t-1+I W')+F W'+5)).dist (av (t-1+I W') (F W')) (aU t A W')+1:=by
 let p:=t-1+I (true::W');let q:=F (true::W');let N:=p+q+5;have i:IsDiag N (⟨N-3,by omega⟩,⟨N-1,by omega⟩):=⟨by dsimp only[N];omega,by dsimp only[N];omega⟩
 have hN':N-((N-1)-(N-3))+1=(t-1+I W')+F W'+5:=by dsimp only[N,p,q];simp;omega
 let T':Tri N:=a9 i (br ((N-1)-(N-3)+1) (by omega)) (O hN'.symm (aU t A W'));have hadj:(assoc N).Adj (aU t A (true::W')) T':=by
  refine dH (by omega) (d:=(⟨t,by omega⟩,⟨N-2,by omega⟩)) ((bt t A (true::W') _).mpr (ac (cG t _ (true::W')))) ?_ ?_
  . intro L;simp only[T',a9,aQ,bi,bc] at L;rcases L with h1|(⟨_,B,_⟩|⟨_,_,h2⟩)
    . have:=aB h1;dsimp only[N,p,q] at this;simp only[cf,bP] at this;omega
    . have:=cV (by omega) (br ((N-1)-(N-3)+1) (by omega));have he:(br ((N-1)-(N-3)+1) (by omega)).1=∅:=dh.mp (by omega);rw[he] at B;exact bE _ B
    . have:=aC h2;simp only[J,bv] at this;dsimp only[N] at this;split_ifs at this<;>omega
  . intro e he K;rw[bt] at he;rcases he with ⟨T,V,U⟩|gL
    . let x':Fin (N-((N-1)-(N-3))+1)×Fin (N-((N-1)-(N-3))+1):=
       (⟨e.1.val,by dsimp only[N,p,q];simp;omega⟩,⟨N-2,by dsimp only[N];omega⟩)
      have B:x'∈(O hN'.symm (aU t A W')).1:=(by rw[aq,bt];left;dsimp only[x',N,p,q] at*;simp at*;omega);refine ca (bR _ (aL ⟨x',B,?_⟩));ext<;>(simp only[J,bv,x'];dsimp only[N,p,q];split_ifs<;>simp at*<;>omega)
    . rw[ap,aQ] at gL;rcases gL with h1|hrest
      . exfalso;apply K;ext;exact af Prod.fst h1;exact af Prod.snd h1
      . have hb:=aD (by simp;omega) hrest;let x':Fin (N-((N-1)-(N-3))+1)×Fin (N-((N-1)-(N-3))+1):=
         (⟨e.1.val,by dsimp only[N,p,q] at*;simp at*;omega⟩,⟨e.2.val,by dsimp only[N,p,q] at*;simp at*;omega⟩)
        have B:x'∈(O hN'.symm (aU t A W')).1:=(by rw[aq,bt];right;have Q:(t-1+I (true::W'))+F (true::W')+3-1=(t-1+I W')+F W'+3:=(by simp;omega);rwa[Q] at hrest);refine ca (bR _ (aL ⟨x',B,?_⟩));ext<;>(simp only[J,bv,x'];dsimp only[N,p,q] at*;split_ifs<;>simp at*<;>omega)
 have C:=dJ i (av p q) T' ((bT p q _).mpr ⟨i,ac ⟨by dsimp only[N,p,q];simp only[cf,bP];omega,by dsimp only[N];omega⟩⟩) (cl _ _)
 have h3:=eb (by dsimp only[N];omega) (bh (⟨N-3,by omega⟩:Fin N) ⟨N-1,by omega⟩ i.1 (av p q)) (bh (⟨N-3,by omega⟩:Fin N) ⟨N-1,by omega⟩ i.1 T')
 have E:O hN' (aG (⟨N-3,by omega⟩:Fin N) ⟨N-1,by omega⟩ i.1 (av p q))=av (t-1+I W') (F W'):=iI (by dsimp only[q];simp) (by dsimp only[p];simp) (by dsimp only[q];simp)
   _ _ (by dsimp only[N];omega) (by dsimp only[N];omega) i.1 hN'
 have D:O hN' (aG (⟨N-3,by omega⟩:Fin N) ⟨N-1,by omega⟩ i.1 T')=aU t A W':=by dsimp only[T'];rw[ej i,ba,ce]
 have G:=bk hN' (aG (⟨N-3,by omega⟩:Fin N) ⟨N-1,by omega⟩ i.1 (av p q)) (aG (⟨N-3,by omega⟩:Fin N) ⟨N-1,by omega⟩ i.1 T')
 rw[E,D] at G;dsimp only at C h3;rw[h3,zero_add] at C;have H:=ea (by omega) (R:=av p q) hadj;dsimp only[N,p,q] at H C G;omega
lemma kD (t:ℕ) (E:1<=t) (W:List Bool) :(assoc ((t-1+I W)+F W+5)).dist (av (t-1+I W) (F W)) (aU t E W)<=W.length+t+1+aZ true W:=by
 suffices ∀L:ℕ,∀(W:List Bool),W.length=L->∀(t:ℕ) (E:1<=t),(assoc ((t-1+I W)+F W+5)).dist (av (t-1+I W) (F W)) (aU t E W)<=W.length+t+1+aZ true W from this W.length W rfl t E
 intro L;induction L with
 | zero=>
  intro W hL t E;cases W with
  | cons _ _=>simp at hL
  | nil=>
   let p:=t-1+I [];let q:=F [];let N:=p+q+5;have B:IsDiag N (⟨t+1,by dsimp only[N,p,q];simp;omega⟩,⟨t+3,by dsimp only[N,p,q];simp;omega⟩):=⟨by simp,by dsimp only[N,p,q];simp⟩
   have C:N-((t+3)-(t+1))+1=t+3:=by dsimp only[N,p,q];simp;omega
   let A:Tri (t+3):=
    dd (by omega) ((Icc 1 t).attach.image fun i=>(⟨i.1,by have:=(mem_Icc.mp i.2).2;omega⟩,⟨t+2,by omega⟩)) (fun d hd=>by obtain⟨i,_,rfl⟩:=an hd;have:=mem_Icc.mp i.2;exact⟨by dsimp;omega,by dsimp;omega⟩) (fun d1 h₁ d0 h₂=>by
      obtain⟨_,_,rfl⟩:=an h₁;obtain⟨_,_,rfl⟩:=an h₂;rintro (⟨_,_,c3⟩|⟨_,_,c3⟩)<;>simp only[au] at c3<;>omega)
     (by rw[cM _ (fun _ _ h=>cN (aB h)),
         card_attach,Nat.card_Icc];omega)
   let T':Tri N:=a9 B (br ((t+3)-(t+1)+1) (by omega)) (O C.symm A);have hadj:(assoc N).Adj (aU t E []) T':=by
    refine dH (by omega) (d:=(⟨t,by dsimp only[N,p,q];simp;omega⟩,⟨t+2,by dsimp only[N,p,q];simp;omega⟩)) ((bt t E [] _).mpr (ac (by simp[ap,show t-1+0+0+3=t+2 by omega]))) ?_ ?_
    . intro V;simp only[T',a9,aQ,bi,bc] at V;rcases V with h1|(⟨_,X,_⟩|⟨x,X,h2⟩)
      . have:=aB h1;simp at this
      . have:=cV (by omega) (br ((t+3)-(t+1)+1) (by omega));have he:(br ((t+3)-(t+1)+1) (by omega)).1=∅:=dh.mp (by omega);rw[he] at X;exact bE _ X
      . rw[aq] at X;obtain⟨i,_,hi⟩:=an X;have h2':=aC h2;simp only[J,bv] at h2';have e0:x.2.val=t+2:=(by have:=aC hi;simpa using this.symm);split_ifs at h2'<;>omega
    . intro e he U;rw[bt] at he;rcases he with ⟨g1,g2,g3⟩|gL
      . let x:Fin (N-((t+3)-(t+1))+1)×Fin (N-((t+3)-(t+1))+1):=
         (⟨e.1.val,by omega⟩,⟨t+2,by omega⟩)
        have X:x∈(O C.symm A).1:=(by rw[aq];exact aL ⟨⟨e.1.val,mem_Icc.mpr ⟨g1,g2⟩⟩,mem_attach _ _,al (ad rfl) (ad rfl)⟩);refine ca (bR _ (aL ⟨x,X,?_⟩));ext<;>(simp only[J,bv,x];split_ifs<;>dsimp only[N,p,q] at*<;>simp at*<;>omega)
      . exfalso;simp[ap] at gL;apply U;ext;exact gL.1;dsimp;omega
   have a4:=dJ B (av p q) T' ((bT p q _).mpr ⟨B,ac ⟨by dsimp only[p,q];simp;omega,by dsimp only[p,q];simp;omega⟩⟩) (cl _ _)
   have h3:=eb (by dsimp;omega) (bh (⟨t+1,by dsimp only[N,p,q];simp;omega⟩:Fin N) ⟨t+3,by dsimp only[N,p,q];simp;omega⟩ B.1 (av p q)) (bh (⟨t+1,by dsimp only[N,p,q];simp;omega⟩:Fin N) ⟨t+3,by dsimp only[N,p,q];simp;omega⟩ B.1 T')
   have b3:O C (aG (⟨t+1,by dsimp only[N,p,q];simp;omega⟩:Fin N) ⟨t+3,by dsimp only[N,p,q];simp;omega⟩ B.1 (av p q))=br (t+3) (by omega):=by
    apply aV;intro f hf;have c0:=hf;rw[aq] at hf;obtain⟨bs,a5⟩:=ar hf;obtain⟨e,he,b4⟩:=an bs;rw[bT] at he;refine bd ⟨bp _,(O C _).2.1 f c0,?_⟩;have h1:f.1.val=(bA (⟨t+1,by dsimp only[N,p,q];simp;omega⟩:Fin N) ⟨t+3,by dsimp only[N,p,q];simp;omega⟩ B.1 e.1).val:=by have:=aB b4;simpa only[J] using this.symm
    have h2:f.2.val=(bA (⟨t+1,by dsimp only[N,p,q];simp;omega⟩:Fin N) ⟨t+3,by dsimp only[N,p,q];simp;omega⟩ B.1 e.2).val:=by have:=aC b4;simpa only[J] using this.symm
    rw[bm] at h1 h2;have hd1:=a5.1;dsimp only at h1 h2 hd1;rcases he.2 with ⟨ha,_⟩|⟨ha,hb⟩<;>dsimp only[p,q] at ha<;>simp only[dM,dF] at ha<;>split_ifs at h1 h2<;>omega
   have a7:O C (aG (⟨t+1,by dsimp only[N,p,q];simp;omega⟩:Fin N) ⟨t+3,by dsimp only[N,p,q];simp;omega⟩ B.1 T')=A:=by dsimp only[T'];rw[ej B,ba,ce]
   have T:=bk C (aG (⟨t+1,by dsimp only[N,p,q];simp;omega⟩:Fin N) ⟨t+3,by dsimp only[N,p,q];simp;omega⟩ B.1 (av p q)) (aG (⟨t+1,by dsimp only[N,p,q];simp;omega⟩:Fin N) ⟨t+3,by dsimp only[N,p,q];simp;omega⟩ B.1 T')
   rw[b3,a7] at T;dsimp only at a4 h3;rw[h3,zero_add] at a4;have d2:=(f6 (by omega) A).2;have d6:(A.1.filter (fun d=>d.1.val≠0)).card<=t:=by have c1:=card_filter_le A.1 (fun d=>d.1.val≠0);have hc:=cV (by omega) A;omega
   have D:=ea (by omega) (R:=av p q) hadj;dsimp only[N,p,q] at D a4 T;simp only[List.length_nil,aZ,add_zero] at*;omega
 | succ L ih=>
  intro W hL t E;cases W with
  | nil=>simp at hL
  | cons x W'=>
   have hL':W'.length=L:=(by simpa using hL);let p:=t-1+I (x::W');let q:=F (x::W');let N:=p+q+5;cases x with
   | true=>have b5:=iN t E W';have c2:=ih W' hL' t E;rw[bY,e9];omega
   | false=>
    have b7:aZ true (false::W')=1+min (aZ false W') (aZ true W'):=(by simpa[S] using eI true W');by_cases c1:aZ true W'<=aZ false W'
    . have hN':N=((t+1)-1+I W')+F W'+5:=by dsimp only[N,p,q];simp;omega
      let T':Tri N:=O hN'.symm (aU (t+1) (by omega) W');have hadj:(assoc N).Adj (aU t E (false::W')) T':=by
       refine dH (by omega) (d:=(⟨t,by omega⟩,⟨N-2,by omega⟩)) ((bt t E (false::W') _).mpr (ac (cG t _ (false::W')))) ?_ ?_
       . intro V;rw[aq,bt] at V;rcases V with ⟨_,_,h3⟩|hL
         . dsimp only[N,p,q] at h3;simp at h3;omega
         . have:=aD (by omega) hL;dsimp only at this;omega
       . intro e he U;rw[bt] at he;rw[aq,bt];rcases he with ⟨g1,g2,g3⟩|gL
         . left;dsimp only;simp only[cb,bW] at g3;omega
         . right;rw[ap,aQ] at gL;rcases gL with h1|hrest
           . exfalso;apply U;ext;exact af Prod.fst h1;exact af Prod.snd h1
           . have hy:(t-1+I (false::W'))+F (false::W')+3=(t+1-1+I W')+F W'+3:=by simp;omega
             rwa[hy] at hrest
      have b6:O hN' (av p q)=av ((t+1)-1+I W') (F W'):=fh (by dsimp only[p];simp;omega) (by dsimp only[q];simp) hN';have D:=ea (by omega) (R:=av p q) hadj;have T:=bk hN' (av p q) T';dsimp only[T'] at T D;rw[b6,ba,ce] at T;have c2:=ih W' hL' (t+1) (by omega);rw[bY,b7];dsimp only[N,p,q] at D T;omega
    . have d4:=kC t E (false::W');let Q:=I (false::W');let K:=F (false::W');let G:=(1-1+Q)+K+5;have bz:G=Q+(1-1+K)+5:=(by dsimp only[G];omega);let Y:Tri G:=O bz.symm (dW 1 aw (false::W'));have hadj:(assoc G).Adj (aU 1 aw (false::W')) Y:=by
       refine dH (by omega) (d:=(⟨1,by omega⟩,⟨G-1,by omega⟩)) ((bt 1 aw (false::W') _).mpr (ab ⟨aw,aw,rfl⟩)) ?_ ?_
       . intro V;rw[aq,fN] at V;rcases V with ⟨h1,_,_⟩|hL
         . simp at h1
         . have:=aD (by omega) hL;dsimp only[G,Q,K] at this;omega
       . intro e he U;rw[bt] at he;rw[aq,fN];rcases he with ⟨g1,g2,g3⟩|gL
         . exfalso;apply U;ext<;>dsimp only[G,Q,K]<;>omega
         . right;simpa[G,Q,K] using gL
      have D:=ea (by omega) (R:=av (1-1+Q) K) hadj;have Z:(assoc G).dist (av (1-1+Q) K) Y=(assoc ((1-1+I (true::W'.map (!·)))+F (true::W'.map (!·))+5)).dist (av (1-1+I (true::W'.map (!·))) (F (true::W'.map (!·)))) (aU 1 aw (true::W'.map (!·))):=(by have H:(1-1+I ((false::W').map (!·)))+F ((false::W').map (!·))+5=G:=(by dsimp only[G,Q,K];rw[cc,b9];omega);have b0:O H (db (av (1-1+I ((false::W').map (!·))) (F ((false::W').map (!·)))))=av (1-1+Q) K:=gA (by dsimp only[K];rw[cc];omega) (by dsimp only[Q];rw[b9];omega) H;have a6:O H (db (aU 1 aw ((false::W').map (!·))))=Y:=(by dsimp only[Y,dW];rw[ba]);have h1:=bk H (db (av (1-1+I ((false::W').map (!·))) (F ((false::W').map (!·))))) (db (aU 1 aw ((false::W').map (!·))));rw[b0,a6,gy] at h1;exact h1);have b5:=iN 1 aw (W'.map (!·));have d3:=ih (W'.map (!·)) (by simp[hL']) 1 aw;have d5:aZ true (W'.map (!·))=aZ false W':=(by simpa using fa false W');have cs:(W'.map (!·)).length=W'.length:=(by simp);rw[bY,b7];dsimp only[G,Q,K] at D Z;omega
lemma ed {m0 m1 m2 m3:ℕ} (d:Fin (o m0 m1 m2 m3)×Fin (o m0 m1 m2 m3)) :d∈(am m0 m1 m2 m3).1↔eD m0 m1 m2 m3 d:=by simp[am]
lemma kE {m n:ℕ} (h:m=n) {T U:Tri m} (hadj:(assoc m).Adj T U) :(assoc n).Adj (O h T) (O h U):=by subst h;simpa[ce] using hadj
lemma kF {n:ℕ} (k:ℕ) {T U:Tri n} (hadj:(assoc n).Adj T U) :(assoc n).Adj (az k T) (az k U):=by
 by_cases e:n=0
 . subst e;exact be hadj (fun h=>h.1 (by apply cN;ext ⟨a,_⟩;exact Fin.elim0 a))
 . have:=(dZ n k).map_rel_iff.mpr hadj;simpa[dZ,e] using this
lemma cX {n:ℕ} (k:ℕ) (T:Tri n) (d:aK n) :d∈(az k T).1↔∃e∈T.1,aA k e=d:=by simp[az]
lemma kG {n:ℕ} {a b:aK n} (h:Crosses a b) :a.1≠a.2/\a.1≠b.1/\a.1≠b.2/\a.2≠b.1/\a.2≠b.2/\b.1≠b.2:=by
 rcases h with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩<;>simp only[au] at h1 h2 h3<;>
  refine⟨?_,?_,?_,?_,?_,?_⟩<;>intro e<;>have:=af Fin.val e<;>omega
lemma kH {N n:ℕ} (k:ℕ) (φ:Fin N->Fin n) {d d':aK N} (e:Crosses (J φ (aA k d)) (J φ (aA k d'))) :
 let ψ:=fun v=>φ (ak k v)
 ψ d.1≠ψ d.2/\ψ d.1≠ψ d'.1/\ψ d.1≠ψ d'.2/\
 ψ d.2≠ψ d'.1/\ψ d.2≠ψ d'.2/\ψ d'.1≠ψ d'.2:=by
 have i:=kG e;simp only[J,aA,bu] at i;split_ifs at i<;>exact⟨by tauto,by tauto,by tauto,by tauto,by tauto,by tauto⟩
lemma gB {K β Y:Type*} [DecidableEq K] [DecidableEq β] [DecidableEq Y] {A i C B:K} {f:K->β} {g:K->Y} {b₀:β} {c₀:Y} {x₀:K} (D:f A≠f i/\f A≠f C/\f A≠f B/\f i≠f C/\f i≠f B/\f C≠f B) (E:g A≠g i/\g A≠g C/\g A≠g B/\g i≠g C/\g i≠g B/\g C≠g B) (U:∀v,f v=b₀\/g v=c₀\/v=x₀):False:=by
 have hv:A≠i/\A≠C/\A≠B/\i≠C/\i≠B/\C≠B:=⟨fun h=>D.1 (af f h),fun h=>D.2.1 (af f h),fun h=>D.2.2.1 (af f h),fun h=>D.2.2.2.1 (af f h),fun h=>D.2.2.2.2.1 (af f h),fun h=>D.2.2.2.2.2 (af f h)⟩;let S:bf K:={A,i,C,B};have V:S.card=4:=by simp only[S];rw[card_insert_of_notMem (by simp[hv.1,hv.2.1,hv.2.2.1]),card_insert_of_notMem (by simp[hv.2.2.2.1,hv.2.2.2.2.1]),card_insert_of_notMem (by simp[hv.2.2.2.2.2]),card_singleton]
 let T:K->Fin 3:=fun v=>if f v=b₀ then 0 else if g v=c₀ then 1 else 2;have X:Set.InjOn T S:=by
  intro a ha b hb e;by_contra Q;have Z:f a≠f b:=by
   simp only[S,mem_coe,aQ,bo] at ha hb;rcases ha with rfl|rfl|rfl|rfl<;>rcases hb with rfl|rfl|rfl|rfl<;>
    first | exact be rfl Q | exact D.1 | exact D.1.symm | exact D.2.1 | exact D.2.1.symm | exact D.2.2.1 | exact D.2.2.1.symm | exact D.2.2.2.1 | exact D.2.2.2.1.symm | exact D.2.2.2.2.1 | exact D.2.2.2.2.1.symm | exact D.2.2.2.2.2 | exact D.2.2.2.2.2.symm
  have a4:g a≠g b:=by
   simp only[S,mem_coe,aQ,bo] at ha hb;rcases ha with rfl|rfl|rfl|rfl<;>rcases hb with rfl|rfl|rfl|rfl<;>
    first | exact be rfl Q | exact E.1 | exact E.1.symm | exact E.2.1 | exact E.2.1.symm | exact E.2.2.1 | exact E.2.2.1.symm | exact E.2.2.2.1 | exact E.2.2.2.1.symm | exact E.2.2.2.2.1 | exact E.2.2.2.2.1.symm | exact E.2.2.2.2.2 | exact E.2.2.2.2.2.symm
  dsimp only[T] at e;by_cases H:f a=b₀<;>by_cases G:f b=b₀
  . exact Z (H.trans G.symm)
  . simp only[H,G,↓reduceIte] at e;split_ifs at e<;>exact be e (by decide)
  . simp only[H,G,↓reduceIte] at e;split_ifs at e<;>exact be e (by decide)
  . by_cases L:g a=c₀<;>by_cases N:g b=c₀
    . exact a4 (L.trans N.symm)
    . simp only[H,G,L,N,↓reduceIte] at e;exact be e (by decide)
    . simp only[H,G,L,N,↓reduceIte] at e;exact be e (by decide)
    . rcases U a with ha'|ha'|ha'
      . exact H ha'
      . exact L ha'
      . rcases U b with hb'|hb'|hb'
        . exact G hb'
        . exact N hb'
        . exact Q (ha'.trans hb'.symm)
 have a5:S.card<=(univ:bf (Fin 3)).card:=card_le_card_of_injOn T (fun _ _=>bp _) X;simp[V] at a5
lemma eO {N n:ℕ} (k:ℕ) (hn:3<=n) (φ:Fin N->Fin n) (G:cu φ) (D:cz φ) {T U:Tri N} (hadj:(assoc N).Adj T U) :push φ G D (az k T)=push φ G D (az k U)\/((assoc n).Adj (push φ G D (az k T)) (push φ G D (az k U))/\∀d d',T.1 \ U.1={d}->U.1 \ T.1={d'}->
    let ψ:=fun v=>φ (ak k v)
    ψ d.1≠ψ d.2/\ψ d.1≠ψ d'.1/\ψ d.1≠ψ d'.2/\
    ψ d.2≠ψ d'.1/\ψ d.2≠ψ d'.2/\ψ d'.1≠ψ d'.2):=by
 have hN:3<=N:=by
  have b6:n<=N:=by simpa using Fintype.card_le_of_surjective φ D
  omega
 rcases eh hn φ G D (kF k hadj) with a6|⟨hadj',e,e',a7,Z,K⟩
 . exact ab a6
 . right;refine⟨hadj',fun d d' hd hd'=>?_⟩
   have i:∀{A B:Tri N} {x:aK N},A.1 \ B.1={x}->(az k A).1 \ (az k B).1={aA k x}:=by
    intro A B x X;have a4:(az k A).1 \ (az k B).1⊆{aA k x}:=by intro y hy;obtain⟨b5,b0⟩:=cq hy;obtain⟨z,b3,rfl⟩:=(cX k A y).mp b5;have C:z∉B.1:=fun h=>b0 ((cX k B _).mpr ⟨z,h,rfl⟩);have b4:z=x:=bo.mp (X▸dl ⟨b3,C⟩);rw[b4];exact ct _
    have hmem:aA k x∈(az k A).1 \ (az k B).1:=by
     have L:x∈A.1:=(cq (X▸ct x)).1;have a5:x∉B.1:=(cq (X▸ct x)).2;refine dl ⟨(cX k A _).mpr ⟨x,L,rfl⟩,fun h=>?_⟩;obtain⟨z,C,hz⟩:=(cX k B _).mp h;have V:z=x:=by
      have h1:=af (aA (N-k%N)) hz;rw[dx,dx] at h1;have Y:(k+(N-k%N))%N=0:=by
       have hk:=Nat.mod_lt k (by omega:0 < N);rw[Nat.add_mod];by_cases h0:k%N=0
       . simp[h0]
       . rw[aW (by omega:N-k%N < N),show k%N+(N-k%N)=N by omega,Nat.mod_self]
      have Q:∀u:aK N,u.1<=u.2->aA (k+(N-k%N)) u=u:=fun u hu=>by
       unfold aA bu;have hr:∀v:Fin N,ak (k+(N-k%N)) v=v:=fun v=>by
        ext;simp only[ak];rw[Nat.add_mod,Y,add_zero,Nat.mod_mod,aW v.isLt]
       simp[hr,hu]
      rw[Q z (b8 (B.2.1 z C)).le,Q x (b8 (A.2.1 x L)).le] at h1;exact h1
     exact a5 (V▸C)
    exact subset_antisymm a4 (singleton_subset_iff.mpr hmem)
   have H:e=aA k d:=bo.mp ((i hd)▸a7▸ct e);have E:e'=aA k d':=bo.mp ((i hd')▸Z▸ct e');rw[H,E] at K;exact kH k φ K
lemma fO {N m:ℕ} (k:ℕ) (φ:Fin N->Fin m) (e:aK N) (d:aK m) (i:J φ (aA k e)=d) :(d.1.val=(φ (ak k e.1)).val/\d.2.val=(φ (ak k e.2)).val)\/(d.1.val=(φ (ak k e.2)).val/\d.2.val=(φ (ak k e.1)).val):=by
 have h1:=aB i;have h2:=aC i;simp only[J,aA,bu] at h1 h2;split_ifs at h1 h2
 . exact ab ⟨h1.symm,h2.symm⟩
 . exact ac ⟨h1.symm,h2.symm⟩
lemma kI (X T Q:List Bool) :
 let V:=ae [] X Q;let Y:=ag [] X
 let r2:=ah [] T Q;let r3:=ai [] T
 let N:=o V Y r2 r3
 let B:=I Q;let L:=F Q;let xR:=1+B;let H2:=V+Y+2
 let zL:=H2+1;let Z:=zL+L
 ∃(C:ℕ) (i:Fin N->Fin (B+L+4)) (a5:cu i) (a6:cz i),(∀v:Fin N,(i (ak C v)).val=if v.val=0\/Z < v.val then 0 else if v.val<=xR then v.val else if v.val<=H2 then B+2 else v.val-zL+(B+3))/\push i a5 a6 (az C (am V Y r2 r3))=aI B L/\push i a5 a6 (az C (bg [] [] X T Q))=aY Q:=by
 intro V Y r2 r3 N B L xR H2 zL Z;let b4:=I X;let a7:=F X;let b5:=I T;let b3:=F T;have c1:V=1+B+b4:=by simp[V,ae,B,b4]
 have c2:Y=1+a7:=by simp[Y,ag,a7]
 have c3:r2=1+L+b5:=by simp[r2,ah,L,b5]
 have c0:r3=1+b3:=by simp[r3,ai,b3]
 have hN:N=V+Y+r2+r3+4:=rfl;let yS:=V+2+a7;let C:=N-(Z+1);let G0:=N-1-Z;let i:Fin N->Fin (B+L+4):=fun j=>
  if _:j.val<=G0 then ⟨0,by omega⟩
  else if _:j.val<=G0+B+1 then ⟨j.val-G0,by omega⟩
  else if _:j.val<=N-2-L then ⟨B+2,by omega⟩
  else ⟨j.val-(N-2-L)+(B+2),by have:=j.isLt;omega⟩
 have D:∀j:Fin N,(i j).val=if j.val<=G0 then 0 else if j.val<=G0+B+1 then j.val-G0 else if j.val<=N-2-L then B+2 else j.val-(N-2-L)+(B+2):=fun j=>by
  dsimp only[i];split_ifs<;>rfl
 have a5:cu i:=fun a b bs=>by
  simp only[bb,D] at bs ⊢;split_ifs<;>omega
 have a6:cz i:=fun y=>by
  have hy:=y.isLt;by_cases h0:y.val=0
  . exact⟨⟨0,by omega⟩,by ext;simp[D,h0]⟩
  . by_cases h1:y.val<=B+1
    . exact⟨⟨G0+y.val,by omega⟩,by ext;rw[D];dsimp only;split_ifs<;>omega⟩
    . by_cases h2:y.val=B+2
      . exact⟨⟨N-2-L,by omega⟩,by ext;rw[D];dsimp only;split_ifs<;>omega⟩
      . exact⟨⟨N-2-L+(y.val-(B+2)),by omega⟩,by ext;rw[D];dsimp only;split_ifs<;>omega⟩
 have U:∀v:Fin N,(i (ak C v)).val=if v.val=0\/Z < v.val then 0 else if v.val<=xR then v.val else if v.val<=H2 then B+2 else v.val-zL+(B+3):=fun v=>by
  have hv:=v.isLt;have b6:(ak C v).val=if v.val<=Z then v.val+G0 else v.val-(Z+1):=by
   simp only[ak];split_ifs with h
   . rw[aW (by omega)];omega
   . rw[show v.val+C=N+(v.val-(Z+1)) by omega,di,aW (by omega)]
  rw[D,b6];split_ifs<;>omega
 refine⟨C,i,a5,a6,U,?_,?_⟩
 . apply aV;intro d hd;obtain⟨a4,G⟩:=ar hd;obtain⟨e',he',b0⟩:=an a4;obtain⟨e,he,rfl⟩:=(cX C _ e').mp he';rw[ed] at he;rw[bQ];refine⟨G,?_⟩;have h1:=G.1;have h2:=G.2;have b7:=he.1.1;have A:=fO C i e d b0;have K:=U e.1;have H:=U e.2;rcases he.2 with ⟨ha,hb|hb|hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
   . have h10:(i (ak C e.1)).val=0:=by rw[K,ao (ab ha)]
     rw[h10] at A;rcases A with ⟨m1,m2⟩|⟨m1,m2⟩
     . left;exact⟨m1,by rw[H] at m2;split_ifs at m2<;>omega⟩
     . exfalso;omega
   . have h10:(i (ak C e.1)).val=0:=by rw[K,ao (ab ha)]
     have E:(i (ak C e.2)).val=B+2:=(by rw[H,aj (by omega),aj (by omega),ao (by omega)]);rw[h10,E] at A;rcases A with ⟨m1,m2⟩|⟨m1,m2⟩<;>[exact ab ⟨m1,by omega⟩;omega]
   . have h10:(i (ak C e.1)).val=0:=by rw[K,ao (ab ha)]
     have E:(i (ak C e.2)).val=0:=(by rw[H,ao (ac (by omega))]);rw[h10,E] at A;rcases A with ⟨m1,m2⟩|⟨m1,m2⟩<;>omega
   . have E:(i (ak C e.2)).val=B+2:=by rw[H,aj (by omega),aj (by omega),ao (by omega)]
     have h10:(i (ak C e.1)).val=B+2:=(by rw[K,aj (by omega),aj (by omega),ao (by omega)]);rw[h10,E] at A;rcases A with ⟨m1,m2⟩|⟨m1,m2⟩<;>omega
   . have h10:(i (ak C e.1)).val=B+2:=by rw[K,aj (by omega),aj (by omega),ao (by omega)]
     rw[h10] at A;rcases A with ⟨m1,m2⟩|⟨m1,m2⟩
     . rw[H] at m2;split_ifs at m2<;>[omega;omega;omega;exact ac m1]
     . rw[H] at m1;split_ifs at m1<;>[exact ab ⟨m1,by omega⟩;omega;omega;omega]
 . apply aV;intro d hd;obtain⟨a4,G⟩:=ar hd;obtain⟨e',he',b0⟩:=an a4;obtain⟨e,he,rfl⟩:=(cX C _ e').mp he';have b7:=((bg [] [] X T Q).2.1 e he).1;rw[cp] at he;rw[bX];simp only[bI,bi,dM,dF,add_zero,ap,bo] at he;have h1:=G.1;have h2:=G.2;have A:=fO C i e d b0;have K:=U e.1;have H:=U e.2;rcases he with (((h03|h02)|h01)|h12)|h23
   . have ha:=af Prod.fst h03;have hb:=af Prod.snd h03;have hb':e.2.val=N-1:=(by simpa only[N,V,Y,r2,r3] using hb);have h10:(i (ak C e.1)).val=1:=(by rw[K,aj (by omega),ao (by omega)];omega);have E:(i (ak C e.2)).val=0:=(by rw[H,ao (ac (by omega))]);rw[h10,E] at A;rcases A with ⟨m1,m2⟩|⟨m1,m2⟩<;>omega
   . obtain⟨u,v,bz,hp⟩:=(a8 1 Z Q (by omega) _).mp h02;have hb:=aD (by omega) h02;have d0:=af Prod.fst hp;have cs:=af Prod.snd hp;have h10:(i (ak C e.1)).val=e.1.val:=(by rw[K,aj (by omega),ao (by omega)]);have E:(i (ak C e.2)).val=e.2.val-zL+(B+3):=(by rw[H,aj (by omega),aj (by omega),aj (by omega)]);rw[h10,E] at A;rw[a8 1 (B+L+3) Q (by omega)];rcases A with ⟨m1,m2⟩|⟨m1,m2⟩
     . exact⟨u,v,bz,al (by omega) (by omega)⟩
     . exfalso;omega
   . exfalso;have hb:=aD (by omega) h01;have E:(i (ak C e.2)).val=B+2:=(by rw[H,aj (by omega),aj (by omega),ao (by omega)]);have h10:(i (ak C e.1)).val=B+1\/(i (ak C e.1)).val=B+2:=by rw[K,aj (by omega)];split_ifs<;>omega
     rw[E] at A;rcases h10 with h10|h10<;>rw[h10] at A<;>rcases A with ⟨m1,m2⟩|⟨m1,m2⟩<;>omega
   . exfalso;have ha:=af Prod.fst h12;have hb:=af Prod.snd h12;have h10:(i (ak C e.1)).val=B+2:=(by rw[K,aj (by omega),aj (by omega),ao (by omega)]);have E:(i (ak C e.2)).val=B+3:=(by rw[H,aj (by omega),aj (by omega),aj (by omega)];omega);rw[h10,E] at A;rcases A with ⟨m1,m2⟩|⟨m1,m2⟩<;>omega
   . exfalso;have hw:V+Y+r2+4+F T=N-1:=by omega
     rw[hw] at h23;have hb:=aD (by omega) h23;have E:(i (ak C e.2)).val=0:=(by rw[H,ao (ac (by omega))]);have h10:(i (ak C e.1)).val=0\/(i (ak C e.1)).val=B+L+3:=by rw[K];split_ifs<;>omega
     rw[E] at A;rcases h10 with h10|h10<;>rw[h10] at A<;>rcases A with ⟨m1,m2⟩|⟨m1,m2⟩
     . omega
     . omega
     . omega
     . apply h2;exact⟨m1,by omega⟩
lemma iO (T Y Z:List Bool) :
 let U:=ae [] T Z;let V:=ag [] T
 let r2:=ah [] Y Z;let r3:=ai [] Y
 let N:=o U V r2 r3
 let L:=I T;let G:=F T;let xR:=1+I Z;let X:=U+V+3
 ∃(A:ℕ) (i:Fin N->Fin (L+(1-1+G)+5)) (a4:cu i) (a5:cz i),(∀v:Fin N,(i (ak A v)).val=if v.val < xR\/X<=v.val then 0 else v.val-xR+1)/\push i a4 a5 (az A (am U V r2 r3))=av L (1-1+G)/\push i a4 a5 (az A (bg [] [] T Y Z))=dW 1 aw T:=by
 intro U V r2 r3 N L G xR X;let pC:=I Z;let qC:=F Z;let b3:=I Y;let b0:=F Y;have bz:U=1+pC+L:=by simp[U,ae,pC,L]
 have c0:V=1+G:=by simp[V,ag,G]
 have c1:r2=1+qC+b3:=by simp[r2,ah,qC,b3]
 have bs:r3=1+b0:=by simp[r3,ai,b0]
 have hN:N=U+V+r2+r3+4:=rfl;let yS:=U+2+G;let H2:=U+V+2;let zR:=X+qC;let A:=N-X;let B0:=N-X+xR-1;let i:Fin N->Fin (L+(1-1+G)+5):=fun j=>
  if j.val<=B0 then ⟨0,by omega⟩ else ⟨j.val-B0,by have:=j.isLt;omega⟩
 have D:∀j:Fin N,(i j).val=if j.val<=B0 then 0 else j.val-B0:=fun j=>by
  dsimp only[i];split_ifs<;>rfl
 have a4:cu i:=fun a b b5=>by
  simp only[bb,D] at b5 ⊢;split_ifs<;>omega
 have a5:cz i:=fun y=>by
  have hy:=y.isLt;by_cases h0:y.val=0
  . exact⟨⟨0,by omega⟩,by ext;simp[D,h0]⟩
  . exact⟨⟨B0+y.val,by omega⟩,by ext;rw[D];dsimp only;split_ifs<;>omega⟩
 have Q:∀v:Fin N,(i (ak A v)).val=if v.val < xR\/X<=v.val then 0 else v.val-xR+1:=fun v=>by
  have hv:=v.isLt;have b4:(ak A v).val=if v.val < X then v.val+(N-X) else v.val-X:=by
   simp only[ak];split_ifs with h
   . rw[aW (by omega)]
   . rw[show v.val+A=N+(v.val-X) by omega,di,aW (by omega)]
  rw[D,b4];split_ifs<;>omega
 refine⟨A,i,a4,a5,Q,?_,?_⟩
 . apply aV;intro d hd;obtain⟨a6,E⟩:=ar hd;obtain⟨e',he',a7⟩:=an a6;obtain⟨e,he,rfl⟩:=(cX A _ e').mp he';rw[ed] at he;rw[bT];refine⟨E,?_⟩;have h1:=E.1;have h2:=E.2;have b7:=he.1.1;have B:=fO A i e d a7;have H:=Q e.1;have K:=Q e.2;rcases he.2 with ⟨ha,hb|hb|hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
   . have h10:(i (ak A e.1)).val=0:=by rw[H,ao (ab (by omega))]
     rw[h10] at B;rcases B with ⟨m1,m2⟩|⟨m1,m2⟩
     . left;exact⟨m1,by rw[K] at m2;split_ifs at m2<;>omega⟩
     . exfalso;omega
   . have h10:(i (ak A e.1)).val=0:=by rw[H,ao (ab (by omega))]
     have C:(i (ak A e.2)).val=L+(1-1+G)+4:=(by rw[K,aj (by omega)];omega);rw[h10,C] at B;rcases B with ⟨m1,m2⟩|⟨m1,m2⟩
     . exfalso;apply h2;exact⟨m1,by omega⟩
     . exfalso;omega
   . have h10:(i (ak A e.1)).val=0:=by rw[H,ao (ab (by omega))]
     have C:(i (ak A e.2)).val=0:=(by rw[K,ao (ac (by omega))]);rw[h10,C] at B;rcases B with ⟨m1,m2⟩|⟨m1,m2⟩<;>omega
   . have C:(i (ak A e.2)).val=L+(1-1+G)+4:=by rw[K,aj (by omega)];omega
     rw[C] at B;rcases B with ⟨m1,m2⟩|⟨m1,m2⟩
     . right;exact⟨by rw[H] at m1;split_ifs at m1<;>omega,m2⟩
     . exfalso;rw[H] at m2;split_ifs at m2<;>omega
   . have h10:(i (ak A e.1)).val=L+(1-1+G)+4:=by rw[H,aj (by omega)];omega
     have C:(i (ak A e.2)).val=0:=(by rw[K,ao (ac (by omega))]);rw[h10,C] at B;rcases B with ⟨m1,m2⟩|⟨m1,m2⟩
     . exfalso;omega
     . exfalso;apply h2;exact⟨m1,by omega⟩
 . apply aV;intro d hd;obtain⟨a6,E⟩:=ar hd;obtain⟨e',he',a7⟩:=an a6;obtain⟨e,he,rfl⟩:=(cX A _ e').mp he';rw[cp] at he;rw[fN];simp only[bI,bi,dM,dF,add_zero,ap,bo] at he;have h1:=E.1;have h2:=E.2;have B:=fO A i e d a7;have H:=Q e.1;have K:=Q e.2;rcases he with (((h03|h02)|h01)|h12)|h23
   . exfalso;have ha:=af Prod.fst h03;have hb:=af Prod.snd h03;have hb':e.2.val=N-1:=(by simpa only[N,U,V,r2,r3] using hb);have h10:(i (ak A e.1)).val<=1:=by rw[H];split_ifs<;>omega
     have C:(i (ak A e.2)).val=0:=(by rw[K,ao (ac (by omega))]);rw[C] at B;rcases B with ⟨m1,m2⟩|⟨m1,m2⟩<;>omega
   . exfalso;have hb:=aD (by omega) h02;have h10:(i (ak A e.1)).val<=1:=by rw[H];split_ifs<;>omega
     have C:(i (ak A e.2)).val=0:=(by rw[K,ao (ac (by omega))]);rw[C] at B;rcases B with ⟨m1,m2⟩|⟨m1,m2⟩<;>omega
   . right;obtain⟨u,v,b6,hp⟩:=(a8 xR yS T (by omega) _).mp h01;have hb:=aD (by omega) h01;have c3:=af Prod.fst hp;have c2:=af Prod.snd hp;have h10:(i (ak A e.1)).val=e.1.val-xR+1:=(by rw[H,aj (by omega)]);have C:(i (ak A e.2)).val=e.2.val-xR+1:=(by rw[K,aj (by omega)]);rw[h10,C] at B;rw[a8 1 (L+G+3) T (by omega)];rcases B with ⟨m1,m2⟩|⟨m1,m2⟩
     . exact⟨u,v,b6,al (by omega) (by omega)⟩
     . exfalso;omega
   . left;have ha:=af Prod.fst h12;have hb:=af Prod.snd h12;have h10:(i (ak A e.1)).val=L+G+3:=(by rw[H,aj (by omega)];omega);have C:(i (ak A e.2)).val=0:=(by rw[K,ao (ac (by omega))]);rw[h10,C] at B;rcases B with ⟨m1,m2⟩|⟨m1,m2⟩<;>omega
   . exfalso;have hw:U+V+r2+4+F Y=N-1:=by omega
     rw[hw] at h23;have hb:=aD (by omega) h23;have h10:(i (ak A e.1)).val=0:=(by rw[H,ao (ac (by omega))]);have C:(i (ak A e.2)).val=0:=(by rw[K,ao (ac (by omega))]);rw[h10,C] at B;rcases B with ⟨m1,m2⟩|⟨m1,m2⟩<;>omega
lemma iP {N N' M:ℕ} (C:N=N') (i B:ℕ) (φ:Fin N'->Fin M) (G:cu φ) (E:cz φ) (X:Tri N) :push (φ∘Fin.cast C) (G.comp fun _ _ h=>h) (E.comp fun y=>⟨Fin.cast C.symm y,by ext;simp⟩) (az (i+B) X)=push φ G E (az B (O C (az i X))):=by subst C;apply aV;intro d H;obtain⟨D,A⟩:=ar H;obtain⟨e',he',rfl⟩:=an D;obtain⟨e,he,rfl⟩:=(cX (i+B) X e').mp he';refine bd ⟨aL ⟨aA B (aA i e),(cX B _ _).mpr ⟨aA i e,(aq rfl _ _).mpr ((cX i X _).mpr ⟨e,he,rfl⟩),rfl⟩,?_⟩,A⟩;rw[dx];rfl
lemma gD (D C H G B:List Bool) :
 let A:=C.reverse.map (!·);let i:=D.reverse.map (!·);let W02':=B.reverse.map (!·)
 let Z:=ae D H B;let Y:=ag C H;let r2:=ah C G B;let r3:=ai D G
 let r0':=ae A G W02';let V:=ag i G;let U:=ah i H W02';let r3':=ai A H
 let N:=o Z Y r2 r3;let E:=Z+Y+2;let k:=N-E
 ∃hN:N=o r0' V U r3',O hN (az k (am Z Y r2 r3))=am r0' V U r3'/\O hN (az k (bg D C H G B))=bg A i G H W02':=by
 intro A i W02' Z Y r2 r3 r0' V U r3' N E k;have hF03':I (C.reverse.map (!·))=F C:=by rw[cc,dA]
 have hT03':F (C.reverse.map (!·))=I C:=by rw[b9,dk]
 have hF12':I (D.reverse.map (!·))=F D:=by rw[cc,dA]
 have hT12':F (D.reverse.map (!·))=I D:=by rw[b9,dk]
 have hF02':I (B.reverse.map (!·))=F B:=by rw[cc,dA]
 have hT02':F (B.reverse.map (!·))=I B:=by rw[b9,dk]
 have hr0':r0'=r2:=by dsimp only[r0',r2,ae,ah,A,W02'];omega
 have hr1':V=r3:=by dsimp only[V,r3,ag,ai,i];omega
 have hr2':U=Z:=by dsimp only[U,Z,ah,ae,i,W02'];omega
 have hr3':r3'=Y:=by dsimp only[r3',Y,ai,ag,A];omega
 have hN:N=o r0' V U r3':=by dsimp only[N,o];omega
 have d2:E=Z+Y+2:=rfl;have c2:k=r2+r3+2:=by dsimp only[N,o,E,k];omega
 have a5:∀v:Fin N,(ak k v).val=if v.val < E then v.val+k else v.val-E:=fun v=>by
  have hv:=v.isLt;simp only[ak];split_ifs with h
  . rw[aW (by dsimp only[N,o,E,k] at*;omega)]
  . rw[show v.val+k=N+(v.val-E) by dsimp only[N,o,E,k] at*;omega,
     di,aW (by dsimp only[N,o,E,k] at*;omega)]
 refine⟨hN,?_,?_⟩
 . apply aV;intro d hd;have bz:=hd;rw[aq,cX] at hd;obtain⟨e,he,a4⟩:=hd;rw[ed] at he ⊢;refine⟨(O hN _).2.1 d bz,?_⟩;have h1:=aB a4;have h2:=aC a4;unfold aA bu at h1 h2;dsimp only at h1 h2;have L:=a5 e.1;have K:=a5 e.2;have b6:=he.1.1;have he2:=e.2.isLt;dsimp only[N,o] at he2;split_ifs at h1 h2 with T
   . rw[L] at h1;rw[K] at h2;rcases he.2 with ⟨ha,hb|hb|hb⟩|⟨ha,hb⟩|⟨ha,hb⟩<;>split_ifs at h1 h2
     all_goals first | (left;exact⟨by omega,ab (by omega)⟩) | (left;exact⟨by omega,ac (ab (by omega))⟩) | (left;exact⟨by omega,ac (ac (by omega))⟩) | (right;left;exact⟨by omega,by omega⟩) | (right;right;exact⟨by omega,by omega⟩) | (simp only[bb,L,K] at T;split_ifs at T<;>omega)
   . rw[K] at h1;rw[L] at h2;rcases he.2 with ⟨ha,hb|hb|hb⟩|⟨ha,hb⟩|⟨ha,hb⟩<;>split_ifs at h1 h2
     all_goals first | (left;exact⟨by omega,ab (by omega)⟩) | (left;exact⟨by omega,ac (ab (by omega))⟩) | (left;exact⟨by omega,ac (ac (by omega))⟩) | (right;left;exact⟨by omega,by omega⟩) | (right;right;exact⟨by omega,by omega⟩) | (simp only[bb,L,K] at T;split_ifs at T<;>omega)
 . apply aV;intro d hd;rw[aq,cX] at hd;obtain⟨e,he,a4⟩:=hd;have b6:=((bg D C H G B).2.1 e he).1;rw[cp] at he ⊢;have h1:=aB a4;have h2:=aC a4;unfold aA bu at h1 h2;dsimp only at h1 h2;have L:=a5 e.1;have K:=a5 e.2;have Q:∀(a b a' b':ℕ) (W:List Bool),F W<=b->F (W.reverse.map (!·))<=b'->(e.1.val,e.2.val)∈ap a b W->e.1.val < E->E<=e.2.val->a'+F W=b-E->b'-I W=a+k->(d.1.val,d.2.val)∈ap a' b' (W.reverse.map (!·)):=by
    intro a b a' b' W bs c0 hm he1 he2 ha' hb';obtain⟨u,v,X,hp⟩:=(a8 a b W bs _).mp hm;have d4:I W=I u+I v:=(by rw[X,aX]);have d3:F W=F u+F v:=(by rw[X,aT]);have a6:=af Prod.fst hp;have a7:=af Prod.snd hp;have b7:¬ak k e.1<=ak k e.2:=(by simp only[bb,L,K];rw[ao he1,aj (by omega)];dsimp only[N,o,E,k] at*;omega);rw[aj b7] at h1 h2;rw[K,aj (by omega)] at h1;rw[L,ao he1] at h2;rw[a8 a' b' (W.reverse.map (!·)) c0];refine⟨v.reverse.map (!·),u.reverse.map (!·),by rw[X,List.reverse_append,List.map_append],?_⟩
    rw[cc,dA,b9,dk];exact al (by omega) (by omega)
   have c3:Z=1+I D+I B+I H:=rfl;have d0:Y=1+F H+I C:=rfl;have c1:r2=1+F C+F B+I G:=rfl;have cs:r3=1+F G+F D:=rfl;have d1:N=Z+Y+r2+r3+4:=rfl;simp only[bI,bi] at he ⊢;rcases he with (((h03|h02)|h01)|h12)|h23
   . left;right;have hb:=aD (by dsimp only[o,ae,ag,ah,ai];omega) h03;dsimp only[o,ae,ag,ah,ai] at hb;refine Q 1 (N-1) _ _ D (by omega) (by dsimp only[ae,ag,ah,ai,A,i,W02'];omega) h03 (by omega) (by omega) ?_ ?_
     . dsimp only[ae,ag,ah,ai,A,i,W02'];omega
     . dsimp only[ae,ag,ah,ai,A,i,W02'];omega
   . left;left;left;right;have hb:=aD (by dsimp only[ae,ag,ah,ai];omega) h02;dsimp only[ae,ag,ah,ai] at hb;refine Q _ _ _ _ B (by dsimp only[ae,ag,ah,ai];omega) (by dsimp only[ae,ag,ah,ai,A,i,W02'];omega) h02 (by omega) (by omega) ?_ ?_
     . dsimp only[ae,ag,ah,ai,A,i,W02'];omega
     . dsimp only[ae,ag,ah,ai,A,i,W02'];omega
   . right;have hb:=aD (by dsimp only[ae,ag,ah,ai];omega) h01;dsimp only[ae,ag,ah,ai] at hb;have b5:e.1.val < E:=(by omega);have b4:e.2.val < E:=(by omega);have T:ak k e.1<=ak k e.2:=(by simp only[bb,L,K,ao b5,ao b4];omega);rw[ao T] at h1 h2;rw[L,ao b5] at h1;rw[K,ao b4] at h2;obtain⟨u,v,X,hp⟩:=(a8 _ _ H (by dsimp only[ae,ag];omega) _).mp h01;have a6:=af Prod.fst hp;have a7:=af Prod.snd hp;rw[a8 _ _ H (by dsimp only[ae,ag,ah,ai,A,i,W02'];omega)];refine⟨u,v,X,al ?_ ?_⟩<;>(dsimp only[ae,ag,ah,ai,A,i,W02'] at a6 a7 ⊢;omega)
   . left;left;left;left;have hb:=aD (by dsimp only[ae,ag,ah,ai];omega) h12;dsimp only[ae,ag,ah,ai] at hb;refine Q _ _ 1 (o r0' V U r3'-1) C (by dsimp only[ae,ag];omega) (by dsimp only[o,ae,ag,ah,ai,A,i,W02'];omega) h12 (by omega) (by omega) ?_ ?_
     . dsimp only[ae,ag,ah,ai,A,i,W02'];omega
     . dsimp only[o,ae,ag,ah,ai,A,i,W02'];omega
   . left;left;right;have hb:=aD (by dsimp only[ae,ag,ah,ai];omega) h23;dsimp only[ae,ag,ah,ai] at hb;have b3:¬e.1.val < E:=(by omega);have b0:¬e.2.val < E:=(by omega);have T:ak k e.1<=ak k e.2:=(by simp only[bb,L,K,aj b3,aj b0];omega);rw[ao T] at h1 h2;rw[L,aj b3] at h1;rw[K,aj b0] at h2;obtain⟨u,v,X,hp⟩:=(a8 _ _ G (by dsimp only[ae,ag,ah];omega) _).mp h23;have a6:=af Prod.fst hp;have a7:=af Prod.snd hp;rw[a8 _ _ G (by dsimp only[ae,ag,ah,A,i,W02'];omega)];refine⟨u,v,X,al ?_ ?_⟩<;>(dsimp only[ae,ag,ah,ai,A,i,W02'] at a6 a7 ⊢;omega)
lemma kJ (G i A:List Bool) :
 let Y:=ae [] G A;let Z:=ag [] G
 let r2:=ah [] i A;let r3:=ai [] i
 let N:=o Y Z r2 r3
 let L:=I i;let D:=F i;let zR:=Y+Z+3+F A
 ∃(a5:ℕ) (B:Fin N->Fin (L+(1-1+D)+5)) (a6:cu B) (a4:cz B),(∀v:Fin N,(B (ak a5 v)).val=if v.val=0 then L+D+4 else if v.val < zR then 0 else v.val-zR+1)/\push B a6 a4 (az a5 (am Y Z r2 r3))=av L (1-1+D)/\push B a6 a4 (az a5 (bg [] [] G i A))=dW 1 aw i:=by
 intro Y Z r2 r3 N L D zR;let W02':=A.reverse.map (!·);have hF02':I W02'=F A:=by dsimp only[W02'];rw[cc,dA]
 have hT02':F W02'=I A:=by dsimp only[W02'];rw[b9,dk]
 obtain⟨C,X,V⟩:=gD [] [] G i A;dsimp only[List.reverse_nil,List.map_nil] at C X V;obtain⟨H,T,Q,U,a7,b3,b0⟩:=iO i G W02';let E:=Y+Z+2;let e:=N-E;refine⟨e+H,T∘Fin.cast C,Q.comp fun _ _ h=>h,U.comp fun y=>⟨Fin.cast C.symm y,by ext;simp⟩,?_,?_,?_⟩
 . intro v;have K:Fin.cast C (ak (e+H) v)=ak H (Fin.cast C (ak e v)):=(by ext;simp only[cR,ak];rw[←C,Nat.mod_add_mod,Nat.add_assoc]);rw[Function.comp_apply,K,a7];have hv:=v.isLt;have b5:(ak e v).val=if v.val < E then v.val+e else v.val-E:=by
    simp only[ak];split_ifs with h
    . rw[aW (by dsimp only[N,o,E,e] at*;omega)]
    . rw[show v.val+e=N+(v.val-E) by dsimp only[N,o,E,e] at*;omega,
       di,aW (by dsimp only[N,o,E,e] at*;omega)]
   simp only[cR,b5];have b6:I []=0:=rfl;have b4:F []=0:=rfl;dsimp only[N,o,E,e,zR,Y,Z,r2,r3,ae,ag,ah,ai,L,D] at hv ⊢;simp only[b6,b4,hF02',hT02'] at hv ⊢;split_ifs<;>omega
 . rw[iP C e H T Q U,X];exact b3
 . rw[iP C e H T Q U,V];exact b0
lemma kK (C e E:List Bool) :
 let D:=ae [] C E
 let i:=ag [] C
 let Q:=ah [] e E
 let L:=ai [] e
 (D+i+Q+L+1)+P E+S C+S e<=(assoc (o D i Q L)).dist (am D i Q L) (bg [] [] C e E):=by
 intro D i Q L;let Y:=I E;let qC:=F E;let c3:=I C;let bz:=F C;let c1:=I e;let c2:=F e;let N:=o D i Q L;have h8:D=1+Y+c3:=by simp[D,ae,Y,c3]
 have he:i=1+bz:=by simp[i,ag,bz]
 have hc:Q=1+qC+c1:=by simp[Q,ah,qC,c1]
 have h7:L=1+c2:=by simp[L,ai,c2]
 have hN:N=D+i+Q+L+4:=rfl;let xR:=1+Y;let H2:=D+i+2;let X:=H2+1;let zR:=X+qC;obtain⟨kc,c0,e1,e2,d4,g2,g3⟩:=kI C e E;obtain⟨b0,U,b7,b5,d0,f3,e5⟩:=iO C e E;obtain⟨Z,H,a7,a6,cs,f1,e6⟩:=kJ C e E;let fc:Tri N->Tri (Y+qC+4):=fun T=>push c0 e1 e2 (az kc T);let K:Tri N->Tri (c3+(1-1+bz)+5):=fun T=>push U b7 b5 (az b0 T);let G:Tri N->Tri (c1+(1-1+c2)+5):=fun T=>push H a7 a6 (az Z T);let T:=bg [] [] C e E;have d6:∀{A B:Tri N},(assoc N).Adj A B->(fc A=fc B/\K A=K B/\(G A=G B\/(assoc _).Adj (G A) (G B)))\/(fc A=fc B/\(assoc _).Adj (K A) (K B)/\G A=G B)\/((assoc _).Adj (fc A) (fc B)/\K A=K B/\G A=G B):=by
  intro A B hadj;obtain⟨d,d',hd,hd',_⟩:=eC (by omega) hadj;rcases eO kc (by omega) c0 e1 e2 hadj with d1|⟨g1,e3⟩
  . rcases eO b0 (by omega) U b7 b5 hadj with a5|⟨f2,b6⟩
    . rcases eO Z (by omega) H a7 a6 hadj with V|⟨g0,_⟩
      . exact ab ⟨d1,a5,ab V⟩
      . exact ab ⟨d1,a5,ac g0⟩
    . rcases eO Z (by omega) H a7 a6 hadj with V|⟨_,bs⟩
      . exact ac (ab ⟨d1,f2,V⟩)
      . exact be (gB (f:=fun v=>U (ak b0 v)) (g:=fun v=>H (ak Z v))
         (b₀:=⟨0,by omega⟩) (c₀:=⟨0,by omega⟩) (x₀:=⟨0,by unfold o;omega⟩)
         (b6 d d' hd hd') (bs d d' hd hd') (fun v=>by
          by_cases e4:v.val=0
          . exact ac (ac (ad e4))
          . by_cases b3:v.val < zR
            . exact ac (ab (ad (by rw[cs,aj e4,ao (by dsimp only[zR,X,H2,D,i] at b3 ⊢;omega)])))
            . exact ab (ad (by rw[d0,ao (ac (by dsimp only[zR,X,H2,D,i] at b3 ⊢;omega))])))) id
  . rcases eO b0 (by omega) U b7 b5 hadj with a5|⟨_,b6⟩
    . rcases eO Z (by omega) H a7 a6 hadj with V|⟨_,bs⟩
      . exact ac (ac ⟨g1,a5,V⟩)
      . exact be (gB (f:=fun v=>c0 (ak kc v)) (g:=fun v=>H (ak Z v))
         (b₀:=⟨0,by omega⟩) (c₀:=⟨0,by omega⟩) (x₀:=⟨zR,by dsimp only[zR,X,H2,o,D,i,Q,L,ae,ag,ah,ai] at*;omega⟩)
         (e3 d d' hd hd') (bs d d' hd hd') (fun v=>by
          by_cases b3:v.val=zR
          . exact ac (ac (ad b3))
          . by_cases hlt:v.val=0\/zR < v.val
            . exact ab (ad (by rw[d4,ao (by dsimp only[zR,X,H2,D,i] at hlt ⊢;exact hlt)]))
            . exact ac (ab (ad (by rw[cs,aj (by omega),ao (by dsimp only[zR,X,H2,D,i] at b3 hlt ⊢;omega)]))))) id
    . exact be (gB (f:=fun v=>c0 (ak kc v)) (g:=fun v=>U (ak b0 v))
       (b₀:=⟨Y+2,by omega⟩) (c₀:=⟨0,by omega⟩) (x₀:=⟨xR,by dsimp only[xR,Y,o,D,i,Q,L,ae,ag,ah,ai] at*;omega⟩)
       (e3 d d' hd hd') (b6 d d' hd hd') (fun v=>by
        by_cases d5:v.val=xR
        . exact ac (ac (ad d5))
        . by_cases a4:v.val < xR\/X<=v.val
          . exact ac (ab (ad (by rw[d0,ao (by dsimp only[xR,X,H2,Y,D,i] at a4 ⊢;omega)])))
          . exact ab (ad (by
                rw[d4,aj (by dsimp only[xR,X,H2,Y,D,i] at d5 a4 ⊢;omega),aj (by dsimp only[xR,Y] at d5 a4 ⊢;omega),ao (by dsimp only[X,H2,D,i] at a4 ⊢;omega)])))) id
 obtain⟨w,hw⟩:=(ci (by omega) (am D i Q L) T).exists_walk_length_eq_dist;have b4:=(jq fc K G d6 w).2.2.2;dsimp only[fc,K,G,T] at b4;rw[g2,g3,f3,e5,f1,e6,hw] at b4;have e0:=kx E;have d2:=iM 1 aw C;have d3:=iM 1 aw e;have h5:=fH false C;have h6:=fH false e;have h4:=bS E;have h0:=bS C;have h3:=bS e;dsimp only[T,N,Y,qC,c3,bz,c1,c2,D,i,Q,L] at b4 e0 d2 d3 ⊢;omega
lemma iQ (U C B i A:List Bool) :(assoc (o (ae U B A) (ag C B) (ah C i A) (ai U i))).dist (am (ae U B A) (ag C B) (ah C i A) (ai U i)) (bg U C B i A)<=U.length+(assoc (o (ae [] B A) (ag C B) (ah C i A) (ai [] i))).dist (am (ae [] B A) (ag C B) (ah C i A) (ai [] i)) (bg [] C B i A):=by
 induction U with
 | nil=>simp
 | cons a W' ih=>
  let E:=ae (a::W') B A;let G:=ag C B;let K:=ah C i A;let H:=ai (a::W') i;let r0':=ae W' B A;let r3':=ai W' i;let N:=o E G K H;let N':=o r0' G K r3';cases a with
  | false=>
   have c1:E=r0'+1:=(by simp[E,r0',ae];omega);have bz:H=r3':=(by simp[H,r3',ai]);have hN':N-(2-0)+1=N':=(by dsimp only[N,N',o];omega);have L:IsDiag N (⟨0,by dsimp only[N,o];omega⟩,⟨2,by dsimp only[N,o];omega⟩):=⟨by simp,by dsimp only[N,o];omega⟩
   let T':Tri N:=a9 L (br (2-0+1) (by omega)) (O hN'.symm (bg W' C B i A));have hadj:(assoc N).Adj (bg (false::W') C B i A) T':=by
    refine dH (by dsimp only[N,o];omega) (d:=(⟨1,by dsimp only[N,o];omega⟩,⟨N-1,by dsimp only[N,o];omega⟩)) ((cp _ _ _ _ _ _).mpr (by
         unfold bI;simp only[bi];left;left;left;left;exact cG 1 (N-1) (false::W'))) ?_ ?_
    . intro hm;simp only[T',a9,aQ,bi,bc] at hm;rcases hm with h1|(⟨_,Y,_⟩|⟨_,_,h2⟩)
      . have:=aB h1;simp at this
      . have:=cV (by omega) (br (2-0+1) (by omega));have he:(br (2-0+1) (by omega)).1=∅:=dh.mp (by omega);rw[he] at Y;exact bE _ Y
      . have:=aB h2;simp only[J,bv] at this;split_ifs at this<;>omega
    . intro e he Z;rw[cp] at he;simp only[bI,bi] at he;have cs:=((bg (false::W') C B i A).2.1 e (by rw[cp];unfold bI;simp only[bi];exact he)).1;have he2:2<=e.1.val/\2<=e.2.val:=by
       rcases he with (((h03|h02)|h01)|h12)|h23
       . rw[ap,aQ] at h03;rcases h03 with h1|hrest
         . exfalso;apply Z;ext;exact af Prod.fst h1;exact af Prod.snd h1
         . have:=aD (by dsimp only[o,ae,ag,ah,ai];simp only[bW];omega) hrest;omega
       . have:=aD (by dsimp only[o,ae,ag,ah,ai];omega) h02;simp only[cb] at this;omega
       . have:=aD (by dsimp only[o,ae,ag,ah,ai];omega) h01;simp only[cb] at this;omega
       . have:=aD (by dsimp only[o,ae,ag,ah,ai];omega) h12;dsimp only[ae] at this;simp only[cb] at this;omega
       . have:=aD (by dsimp only[o,ae,ag,ah,ai];omega) h23;dsimp only[ae] at this;simp only[cb] at this;omega
      let x:Fin (N-(2-0)+1)×Fin (N-(2-0)+1):=
       (⟨e.1.val-1,by have:=e.1.isLt;omega⟩,⟨e.2.val-1,by have:=e.2.isLt;omega⟩)
      have Y:x∈(O hN'.symm (bg W' C B i A)).1:=by
       rw[aq,cp];unfold bI;simp only[bi];have Q:∀a b w,F w<=b->(e.1.val,e.2.val)∈ap (a+1) (b+1) w->(e.1.val-1,e.2.val-1)∈ap a b w:=fun a b w hb hm=>by
        obtain⟨u,v,bs,hp⟩:=(a8 (a+1) (b+1) w (by omega) _).mp hm;have d0:F w=F u+F v:=(by rw[bs,aT]);rw[a8 a b w hb];exact⟨u,v,bs,al (by have:=af Prod.fst hp;omega) (by have:=af Prod.snd hp;omega)⟩
       rcases he with (((h03|h02)|h01)|h12)|h23
       . left;left;left;left;rw[ap,aQ] at h03;rcases h03 with h1|hrest
         . exfalso;apply Z;ext;exact af Prod.fst h1;exact af Prod.snd h1
         . refine Q 1 (N'-1) W' (by dsimp only[N',o,r0',G,K,r3',ai];omega) ?_;convert hrest using 2;dsimp only[N',o];omega
       . left;left;left;right;refine Q (1+I W') _ A (by dsimp only[ae,ag,ah,ai];omega) ?_;convert h02 using 2<;>(simp only[ae,ag,ah,ai,cb,bW];omega)
       . left;left;right;refine Q _ _ B (by dsimp only[ae,ag,ah,ai];omega) ?_;convert h01 using 2<;>(simp only[ae,ag,ah,ai,cb,bW];omega)
       . left;right;refine Q _ _ C (by dsimp only[ae,ag,ah,ai];omega) ?_;convert h12 using 2<;>(simp only[ae,ag,ah,ai,cb,bW];omega)
       . right;refine Q _ _ i (by dsimp only[ae,ag,ah,ai];omega) ?_;convert h23 using 2<;>(simp only[ae,ag,ah,ai,cb,bW];omega)
      refine ca (bR _ (aL ⟨x,Y,?_⟩));ext<;>(simp only[J,bv,x];split_ifs<;>omega)
   have T:=dJ L (am E G K H) T' ((ed _).mpr ⟨L,ab ⟨rfl,ab (by dsimp only[E,ae];simp;omega)⟩⟩) (cl _ _);have h3:=eb rfl (bh (⟨0,by dsimp only[N,o];omega⟩:Fin N) ⟨2,by dsimp only[N,o];omega⟩ L.1 (am E G K H)) (bh (⟨0,by dsimp only[N,o];omega⟩:Fin N) ⟨2,by dsimp only[N,o];omega⟩ L.1 T')
   have b5:O hN' (aG (⟨0,by dsimp only[N,o];omega⟩:Fin N) ⟨2,by dsimp only[N,o];omega⟩ L.1 (am E G K H))=am r0' G K r3':=by
    apply aV;intro f hf;have b4:=hf;rw[aq] at hf;obtain⟨a7,a5⟩:=ar hf;obtain⟨g,X,V⟩:=an a7;rw[ed] at X ⊢;refine⟨(O hN' _).2.1 f b4,?_⟩;have h1:f.1.val=(if g.1.val<=0 then g.1.val else if g.1.val < 2 then 0 else g.1.val-1):=(by have:=aB V;simp only[J,bm] at this;simpa using this.symm);have h2:f.2.val=(if g.2.val<=0 then g.2.val else if g.2.val < 2 then 0 else g.2.val-1):=(by have:=aC V;simp only[J,bm] at this;simpa using this.symm);have c2:=X.1.1;have d1:=a5.1;rcases X.2 with ⟨ha,hb|hb|hb⟩|⟨ha,hb⟩|⟨ha,hb⟩<;>split_ifs at h1 h2
    all_goals first | (left;exact⟨by omega,ab (by omega)⟩) | (left;exact⟨by omega,ac (ab (by omega))⟩) | (left;exact⟨by omega,ac (ac (by omega))⟩) | (right;left;exact⟨by omega,by omega⟩) | (right;right;exact⟨by omega,by omega⟩) | omega
   have b3:O hN' (aG (⟨0,by dsimp only[N,o];omega⟩:Fin N) ⟨2,by dsimp only[N,o];omega⟩ L.1 T')=bg W' C B i A:=by dsimp only[T'];rw[ej L,ba,ce]
   have a4:=bk hN' (aG (⟨0,by dsimp only[N,o];omega⟩:Fin N) ⟨2,by dsimp only[N,o];omega⟩ L.1 (am E G K H)) (aG (⟨0,by dsimp only[N,o];omega⟩:Fin N) ⟨2,by dsimp only[N,o];omega⟩ L.1 T')
   rw[b5,b3] at a4;dsimp only at T h3;rw[h3,zero_add] at T;have a6:=ea (by dsimp only[N,o];omega) (R:=am E G K H) hadj;dsimp only[N,N',E,G,K,H,r0',r3'] at a6 T a4;simp only[bY];omega
  | true=>
   have c1:E=r0':=(by simp[E,r0',ae]);have bz:H=r3'+1:=(by simp[H,r3',ai];omega);have hN':(N-2)-0+1=N':=(by dsimp only[N,N',o];omega);have D:IsDiag N (⟨0,by dsimp only[N,o];omega⟩,⟨N-2,by dsimp only[N,o];omega⟩):=⟨by dsimp only[N,o];omega,by dsimp only[N,o];omega⟩
   let T':Tri N:=a9 D (O hN'.symm (bg W' C B i A)) (br (N-(N-2-0)+1) (by dsimp only[N,o];omega));have hadj:(assoc N).Adj (bg (true::W') C B i A) T':=by
    refine dH (by dsimp only[N,o];omega) (d:=(⟨1,by dsimp only[N,o];omega⟩,⟨N-1,by dsimp only[N,o];omega⟩)) ((cp _ _ _ _ _ _).mpr (by
         unfold bI;simp only[bi];left;left;left;left;exact cG 1 (N-1) (true::W'))) ?_ ?_
    . intro hm;simp only[T',a9,aQ,bi,bc] at hm;rcases hm with h1|(⟨x,_,h2⟩|⟨_,Y,_⟩)
      . have:=aB h1;simp at this
      . have:=aC h2;simp only[J,bG] at this;have hlt:=x.2.isLt;dsimp only[N,o] at this hlt;omega
      . have:=cV (by dsimp only[N,o];omega) (br (N-(N-2-0)+1) (by dsimp only[N,o];omega));have he:(br (N-(N-2-0)+1) (by dsimp only[N,o];omega)).1=∅:=dh.mp (by dsimp only[N,o] at this ⊢;omega);rw[he] at Y;exact bE _ Y
    . intro e he Z;rw[cp] at he;simp only[bI,bi] at he;have he2:e.2.val<=N-2:=by
       rcases he with (((h03|h02)|h01)|h12)|h23
       . rw[ap,aQ] at h03;rcases h03 with h1|hrest
         . exfalso;apply Z;ext;exact af Prod.fst h1;exact af Prod.snd h1
         . have:=aD (by dsimp only[N,o,E,G,K,H,ae,ag,ah,ai];simp;omega) hrest;dsimp only[N,o,E,G,K,H,ae,ag,ah,ai] at this ⊢;omega
       . have:=aD (by dsimp only[ae,ag,ah,ai];omega) h02;dsimp only[N,o,E,G,K,H,ae,ag,ah,ai] at this ⊢;simp at this ⊢;omega
       . have:=aD (by dsimp only[ae,ag,ah,ai];omega) h01;dsimp only[N,o,E,G,K,H,ae,ag,ah,ai] at this ⊢;simp at this ⊢;omega
       . have:=aD (by dsimp only[ae,ag,ah,ai];omega) h12;dsimp only[N,o,E,G,K,H,ae,ag,ah,ai] at this ⊢;simp at this ⊢;omega
       . have:=aD (by dsimp only[ae,ag,ah,ai];omega) h23;dsimp only[N,o,E,G,K,H,ae,ag,ah,ai] at this ⊢;simp at this ⊢;omega
      let x:Fin ((N-2)-0+1)×Fin ((N-2)-0+1):=
       (⟨e.1.val,by have:=((bg (true::W') C B i A).2.1 e (by rw[cp];unfold bI;simp only[bi];exact he)).1;omega⟩,⟨e.2.val,by omega⟩)
      have Y:x∈(O hN'.symm (bg W' C B i A)).1:=by
       rw[aq,cp];unfold bI;simp only[bi];rcases he with (((h03|h02)|h01)|h12)|h23
       . left;left;left;left;rw[ap,aQ] at h03;rcases h03 with h1|hrest
         . exfalso;apply Z;ext;exact af Prod.fst h1;exact af Prod.snd h1
         . convert hrest using 2;dsimp only[N',N,o];omega
       . left;left;left;right;convert h02 using 2<;>simp only[ae,ag,ah,ai,cf,bP]
       . left;left;right;convert h01 using 2<;>simp only[ae,ag,ah,ai,cf,bP]
       . left;right;convert h12 using 2<;>simp only[ae,ag,ah,ai,cf,bP]
       . right;convert h23 using 2<;>simp only[ae,ag,ah,ai,cf,bP]
      refine ca (bJ _ (aL ⟨x,Y,?_⟩));ext<;>simp only[J,bG,x]<;>omega
   have T:=dJ D (am E G K H) T' ((ed _).mpr ⟨D,ab ⟨rfl,ac (ac (by dsimp only[N,o,E,G,K,H,ai];simp;omega))⟩⟩) (cl _ _);have h3:=eb (by dsimp only[N,o];omega) (aG (⟨0,by dsimp only[N,o];omega⟩:Fin N) ⟨N-2,by dsimp only[N,o];omega⟩ D.1 (am E G K H)) (aG (⟨0,by dsimp only[N,o];omega⟩:Fin N) ⟨N-2,by dsimp only[N,o];omega⟩ D.1 T')
   have b7:O hN' (bh (⟨0,by dsimp only[N,o];omega⟩:Fin N) ⟨N-2,by dsimp only[N,o];omega⟩ D.1 (am E G K H))=am r0' G K r3':=by
    apply aV;intro f hf;have b4:=hf;rw[aq] at hf;obtain⟨a7,a5⟩:=ar hf;obtain⟨g,X,V⟩:=an a7;rw[ed] at X ⊢;refine⟨(O hN' _).2.1 f b4,?_⟩;have h1:f.1.val=(if g.1.val<=0 then 0 else if g.1.val<=N-2 then g.1.val else N-2):=(by have:=aB V;simp only[J,bV] at this;simpa using this.symm);have h2:f.2.val=(if g.2.val<=0 then 0 else if g.2.val<=N-2 then g.2.val else N-2):=(by have:=aC V;simp only[J,bV] at this;simpa using this.symm);have c2:=X.1.1;have b0:=X.1.2;have c0:=g.2.isLt;dsimp only[N,o] at c0 b0;have c3:g.2.val<=N-2:=by
     dsimp only[N,o];rcases X.2 with ⟨ha,_⟩|⟨ha,_⟩|⟨_,hb⟩
     . by_contra h;exact b0 ⟨ha,by omega⟩
     . omega
     . omega
    have h1':f.1.val=g.1.val:=by rw[h1];split_ifs<;>omega
    have h2':f.2.val=g.2.val:=by rw[h2];split_ifs<;>omega
    rcases X.2 with ⟨ha,hb|hb|hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
    . left;exact⟨by omega,ab (by omega)⟩
    . left;exact⟨by omega,ac (ab (by omega))⟩
    . left;exact⟨by omega,ac (ac (by omega))⟩
    . right;left;exact⟨by omega,by omega⟩
    . right;right;exact⟨by omega,by omega⟩
   have b6:O hN' (bh (⟨0,by dsimp only[N,o];omega⟩:Fin N) ⟨N-2,by dsimp only[N,o];omega⟩ D.1 T')=bg W' C B i A:=by dsimp only[T'];rw[fo D,ba,ce]
   have a4:=bk hN' (bh (⟨0,by dsimp only[N,o];omega⟩:Fin N) ⟨N-2,by dsimp only[N,o];omega⟩ D.1 (am E G K H)) (bh (⟨0,by dsimp only[N,o];omega⟩:Fin N) ⟨N-2,by dsimp only[N,o];omega⟩ D.1 T')
   rw[b7,b6] at a4;dsimp only at T h3;rw[h3,add_zero] at T;have a6:=ea (by dsimp only[N,o];omega) (R:=am E G K H) hadj;dsimp only[N,N',E,G,K,H,r0',r3'] at a6 T a4;simp only[bY];omega
lemma kL (E C i e D:List Bool) :
 let A:=C.reverse.map (!·);let B:=E.reverse.map (!·);let W02':=D.reverse.map (!·)
 (assoc (o (ae E i D) (ag C i) (ah C e D) (ai E e))).dist (am (ae E i D) (ag C i) (ah C e D) (ai E e)) (bg E C i e D)=
 (assoc (o (ae A e W02') (ag B e) (ah B i W02') (ai A i))).dist (am (ae A e W02') (ag B e) (ah B i W02') (ai A i)) (bg A B e i W02'):=by
 intro A B W02';obtain⟨K,G,H⟩:=gD E C i e D;dsimp only[A,B,W02'];rw[←G,←H,bk,eu]
lemma kM (k:ℕ) (W:List Bool) (T:Tri ((k+I W)+F W+5)) (L:∀d:Fin ((k+I W)+F W+5)×Fin ((k+I W)+F W+5),d∈T.1↔ ((d.1.val=0/\2<=d.2.val/\d.2.val<=k+1)\/(d.1.val=k+1/\d.2.val=(k+I W)+F W+4)\/(d.1.val,d.2.val)∈ap (k+1) ((k+I W)+F W+3) W)) :(assoc ((k+I W)+F W+5)).dist (av (k+I W) (F W)) T<=W.length+3+S W:=by
 let N:=(k+I W)+F W+5;have a7:=ie true W;have H:=kD 1 aw W;cases k with
 | zero=>
  have a4:T=aU 1 aw W:=by
   apply aV;intro d hd;rw[L] at hd;rw[bt];rcases hd with ⟨_,h2,h3⟩|⟨h1,h2⟩|hL
   . omega
   . left;exact⟨by omega,by omega,by omega⟩
   . right;simpa using hL
  rw[a4];simpa using (H.trans (by omega))
 | succ k'=>
  have B:IsDiag N (⟨0,by omega⟩,⟨k'+2,by omega⟩):=⟨by simp,by dsimp only[N];omega⟩
  have X:=dJ B (av (k'+1+I W) (F W)) T ((bT _ _ _).mpr ⟨B,ab ⟨rfl,by dsimp;omega⟩⟩) ((L _).mpr (ab ⟨rfl,by simp,by simp⟩))
  have K:bh (⟨0,by omega⟩:Fin N) ⟨k'+2,by omega⟩ B.1 (av (k'+1+I W) (F W))=bh (⟨0,by omega⟩:Fin N) ⟨k'+2,by omega⟩ B.1 T:=by
   apply aV;intro f G;obtain⟨E,i⟩:=ar G;obtain⟨e,he,A⟩:=an E;rw[bT] at he;have h1:f.1.val=(if e.1.val<=0 then 0 else if e.1.val<=k'+2 then e.1.val else k'+2):=(by have:=aB A;simp only[J,bV] at this;simpa using this.symm);have h2:f.2.val=(if e.2.val<=0 then 0 else if e.2.val<=k'+2 then e.2.val else k'+2):=(by have:=aC A;simp only[J,bV] at this;simpa using this.symm);have D:=i.1;have a5:=i.2;dsimp only at D a5;have Q:e.1.val=0/\2<=e.2.val/\e.2.val<=k'+1+1:=by rcases he.2 with ⟨ha,_⟩|⟨ha,_⟩<;>split_ifs at h1 h2<;>omega
   exact bd ⟨aL ⟨e,(L e).mpr (ab Q),A⟩,i⟩
  have C:N-((k'+2)-0)+1=(1-1+I W)+F W+5:=by dsimp only[N];omega
  have V:O C (aG (⟨0,by omega⟩:Fin N) ⟨k'+2,by omega⟩ B.1 (av (k'+1+I W) (F W)))=av (1-1+I W) (F W):=by
   apply aV;intro f G;have a6:=G;rw[aq] at G;obtain⟨E,i⟩:=ar G;obtain⟨e,he,A⟩:=an E;rw[bT] at he ⊢;refine⟨(O C _).2.1 f a6,?_⟩;have h1:f.1.val=(if e.1.val<=0 then 0 else if e.1.val < k'+2 then 0 else e.1.val-(k'+1)):=by
    have:=aB A;simp only[J,bm] at this
    rw[show k'+2-0-1=k'+1 by omega] at this;split_ifs at this ⊢<;>omega
   have h2:f.2.val=(if e.2.val<=0 then 0 else if e.2.val < k'+2 then 0 else e.2.val-(k'+1)):=by
    have:=aC A;simp only[J,bm] at this
    rw[show k'+2-0-1=k'+1 by omega] at this;split_ifs at this ⊢<;>omega
   have D:=i.1;dsimp only at D;rcases he.2 with ⟨ha,hb⟩|⟨ha,hb⟩<;>split_ifs at h1 h2
   all_goals first | (left;exact⟨by omega,by omega⟩) | (right;exact⟨by omega,by omega⟩) | omega
  have U:O C (aG (⟨0,by omega⟩:Fin N) ⟨k'+2,by omega⟩ B.1 T)=aU 1 aw W:=by
   apply aV;intro f G;rw[aq] at G;obtain⟨E,i⟩:=ar G;obtain⟨e,he,A⟩:=an E;rw[L] at he;rw[bt];have h1:f.1.val=(if e.1.val<=0 then 0 else if e.1.val < k'+2 then 0 else e.1.val-(k'+1)):=by
    have:=aB A;simp only[J,bm] at this
    rw[show k'+2-0-1=k'+1 by omega] at this;split_ifs at this ⊢<;>omega
   have h2:f.2.val=(if e.2.val<=0 then 0 else if e.2.val < k'+2 then 0 else e.2.val-(k'+1)):=by
    have:=aC A;simp only[J,bm] at this
    rw[show k'+2-0-1=k'+1 by omega] at this;split_ifs at this ⊢<;>omega
   have D:=i.1;dsimp only at D;rcases he with ⟨ha,_,hb⟩|⟨ha,hb⟩|hL
   . exfalso;split_ifs at h1 h2<;>omega
   . left;split_ifs at h1 h2<;>omega
   . right;obtain⟨u,v,Z,hp⟩:=(a8 (k'+2) _ W (by omega) _).mp hL;have b0:F W=F u+F v:=(by rw[Z,aT]);have b4:=af Prod.fst hp;have b3:=af Prod.snd hp;rw[a8 1 _ W (by omega)];refine⟨u,v,Z,al ?_ ?_⟩<;>split_ifs at h1 h2<;>omega
  have Y:=bk C (aG (⟨0,by omega⟩:Fin N) ⟨k'+2,by omega⟩ B.1 (av (k'+1+I W) (F W))) (aG (⟨0,by omega⟩:Fin N) ⟨k'+2,by omega⟩ B.1 T)
  rw[V,U] at Y;rw[K,SimpleGraph.dist_self,zero_add] at X;dsimp only[N] at X Y H;omega
lemma iR (A i e:List Bool) :
 let B:=ae [] A e;let C:=ag [] A
 let D:=ah [] i e;let E:=ai [] i
 IsDiag (o B C D E) (⟨0,by unfold o;omega⟩,⟨B+C+2+1+F e,by dsimp only[B,C,D,E,o,ae,ag,ah,ai];simp;omega⟩):=by
 refine⟨by dsimp;omega,by rintro⟨_,h⟩;dsimp only[o,ae,ag,ah,ai] at h;simp at h;omega⟩
lemma iS (B C e:List Bool) :
 let i:=ae [] B e;let A:=ag [] B
 IsDiag ((i+A+2+1+F e)-0+1) (⟨1+I e,by dsimp only[i,A,ae,ag];simp;omega⟩,⟨i+A+2,by dsimp only[i,A,ae,ag];simp;omega⟩):=by
 refine⟨by dsimp only[ae,ag];simp;omega,by rintro⟨h,_⟩;dsimp only at h;omega⟩
def cQ (W01 W23 W02:List Bool) (X:Tri (I W02+F W02+4)) :Tri (o (ae [] W01 W02) (ag [] W01) (ah [] W23 W02) (ai [] W23)):=
 let r0:=ae [] W01 W02;let r1:=ag [] W01
 let r2:=ah [] W23 W02;let r3:=ai [] W23
 let xR:=1+I W02;let H2:=r0+r1+2;let zR:=H2+1+F W02
 let S01_tri:Tri (H2-xR+1):=
  O (by dsimp only[H2,xR,r0,r1,ae,ag];simp;omega) (az (I W01+F W01+3) (aY W01))
 let S23_tri:Tri (o r0 r1 r2 r3-(zR-0)+1):=
  O (by dsimp only[o,zR,H2,r0,r1,r2,r3,ae,ag,ah,ai];simp;omega) (aY W23)
 a9 (iR W01 W23 W02) (a9 (iS W01 W23 W02) S01_tri (O (by dsimp only[zR,H2,xR,r0,r1,ae,ag];simp;omega) X)) S23_tri
lemma iT (i:List Bool) (D N:ℕ) (hH:I i+F i+4=N-D+1) (e:Fin (N-D+1)×Fin (N-D+1)) :e∈(O hH (az (I i+F i+3) (aY i))).1↔ (e.1.val+D,e.2.val+D)∈ap D (D+I i+2+F i) i:=by
 let B:=I i;let A:=F i;have C:∀v:Fin (B+A+4),1<=v.val->(ak (B+A+3) v).val=v.val-1:=fun v hv=>by
  simp only[ak];rw[show v.val+(B+A+3)=(B+A+4)+(v.val-1) by omega,di,aW (by have:=v.isLt;omega)]
 rw[aq,cX];constructor
 . rintro⟨g,L,K⟩;have Q:=((aY i).2.1 g L).1;rw[bX] at L;have V:=aD (by omega) L;have G:ak (B+A+3) g.1<=ak (B+A+3) g.2:=(by simp only[bb,C g.1 (by omega),C g.2 (by omega)];omega);have h1:=aB K;have h2:=aC K;unfold aA bu at h1 h2;rw[ao G] at h1 h2;dsimp only at h1 h2;rw[C g.1 (by omega)] at h1;rw[C g.2 (by omega)] at h2;obtain⟨u,v,E,H⟩:=(a8 1 (B+A+3) i (by omega) _).mp L;rw[a8 D (D+B+2+A) i (by omega)];exact⟨u,v,E,al (by have:=af Prod.fst H;omega) (by have:=af Prod.snd H;omega)⟩
 . intro hL;obtain⟨u,v,E,H⟩:=(a8 D (D+B+2+A) i (by omega) _).mp hL;have Y:=af Prod.fst H;have U:=af Prod.snd H;have X:F i=F u+F v:=(by rw[E,aT]);have T:I i=I u+I v:=(by rw[E,aX]);let g:Fin (B+A+4)×Fin (B+A+4):=(⟨e.1.val+1,by omega⟩,⟨e.2.val+1,by omega⟩)
   refine⟨g,(bX i g).mpr ((a8 1 (B+A+3) i (by omega) _).mpr ⟨u,v,E,al (by dsimp only[g];omega) (by dsimp only[g];omega)⟩),?_⟩
   have G:ak (B+A+3) g.1<=ak (B+A+3) g.2:=(by simp only[bb,C g.1 (by dsimp only[g];omega),C g.2 (by dsimp only[g];omega)];dsimp only[g];omega);unfold aA bu;rw[ao G];ext
   . rw[C g.1 (by dsimp only[g];omega)];dsimp only[g];omega
   . rw[C g.2 (by dsimp only[g];omega)];dsimp only[g];omega
lemma gE (A i C:List Bool) (X:Tri (I C+F C+4)) (e:Fin (o (ae [] A C) (ag [] A) (ah [] i C) (ai [] i))× Fin (o (ae [] A C) (ag [] A) (ah [] i C) (ai [] i))) :
 let Q:=ae [] A C;let U:=ag [] A
 let Z:=ah [] i C;let Y:=ai [] i
 let N:=o Q U Z Y
 let B:=1+I C;let yS:=Q+2+F A;let D:=Q+U+2;let E:=D+1+F C
 e∈(cQ A i C X).1↔ (e.1.val=0/\e.2.val=E)\/(e.1.val=B/\e.2.val=D)\/(e.1.val,e.2.val)∈ap B yS A\/(e.1.val,e.2.val)∈ap E (N-1) i\/∃u∈X.1,e.1.val=(if u.1.val<=B then u.1.val else u.1.val+(D-B-1))/\e.2.val=(if u.2.val<=B then u.2.val else u.2.val+(D-B-1)):=by
 intro Q U Z Y N B yS D E;let pC:=I C;let qC:=F C;let K:=I A;let H:=F A;let T:=I i;let L:=F i;have b4:Q=1+pC+K:=by simp[Q,ae,pC,K]
 have b5:U=1+H:=by simp[U,ag,H]
 have b6:Z=1+qC+T:=by simp[Z,ah,qC,T]
 have b3:Y=1+L:=by simp[Y,ai,L]
 have hN:N=Q+U+Z+Y+4:=rfl;have a4:yS=B+K+2+H:=by dsimp only[yS,B];omega
 constructor
 . intro he;simp only[cQ,a9,aQ,bi,bc] at he;rcases he with rfl|(⟨x,rfl|(⟨u,hu,rfl⟩|⟨u,hu,rfl⟩),rfl⟩|⟨x,hx,rfl⟩)
   . left;exact⟨rfl,rfl⟩
   . right;left;exact⟨by simp[J,bG];omega,by simp[J,bG];omega⟩
   . right;right;left;rw[iT A B D _] at hu;rw[a4];simpa[J,bG,add_comm,K,H,B] using hu
   . right;right;right;right;rw[aq] at hu;refine⟨(⟨u.1.val,by have:=u.1.isLt;omega⟩,⟨u.2.val,by have:=u.2.isLt;omega⟩),hu,?_,?_⟩<;>
      (simp only[J,bG,bv];split_ifs<;>omega)
   . right;right;right;left;rw[aq,bX] at hx;obtain⟨s,r,G,V⟩:=(a8 1 (T+L+3) i (by omega) _).mp hx;have b0:F i=F s+F r:=(by rw[G,aT]);have a7:I i=I s+I r:=(by rw[G,aX]);have a6:=af Prod.fst V;have a5:=af Prod.snd V;rw[a8 E (N-1) i (by omega)];refine⟨s,r,G,al ?_ ?_⟩<;>
      (simp only[J,bv];dsimp only[E,D,Q,U] at a6 a5 ⊢;split_ifs<;>omega)
 . intro hc;simp only[cQ,a9,aQ,bi,bc];rcases hc with ⟨h1,h2⟩|⟨h1,h2⟩|h01|h23|⟨u,hu,h1,h2⟩
   . left;exact al (ad h1) (ad h2)
   . right;left;refine⟨(⟨B,by omega⟩,⟨D,by omega⟩),ab rfl,?_⟩
     ext<;>simp[J,bG,h1,h2]
   . right;left;have hb:=aD (by omega) h01;let u:Fin (D-B+1)×Fin (D-B+1):=(⟨e.1.val-B,by omega⟩,⟨e.2.val-B,by omega⟩)
     have hu:u∈(O (by omega:K+H+4=D-B+1) (az (K+H+3) (aY A))).1:=by rw[iT A B D _];rw[←a4];convert h01 using 1;ext<;>(dsimp only[u];omega)
     refine⟨_,ac (ab ⟨u,hu,rfl⟩),?_⟩
     ext<;>simp only[J,bG,u]<;>omega
   . right;right;obtain⟨s,r,G,V⟩:=(a8 E (N-1) i (by omega) _).mp h23;have hb:=aD (by omega) h23;have b0:F i=F s+F r:=(by rw[G,aT]);have a7:I i=I s+I r:=(by rw[G,aX]);have a6:=af Prod.fst V;have a5:=af Prod.snd V;let u:Fin (N-(E-0)+1)×Fin (N-(E-0)+1):=(⟨e.1.val-E+1,by omega⟩,⟨e.2.val-E+1,by omega⟩)
     have hu:u∈(O (by omega:T+L+4=N-(E-0)+1) (aY i)).1:=(by rw[aq,bX,a8 1 (T+L+3) i (by omega)];exact⟨s,r,G,al (by dsimp only[u];omega) (by dsimp only[u];omega)⟩);refine⟨u,hu,?_⟩;ext<;>(simp only[J,bv,u];split_ifs<;>omega)
   . right;left;let u':Fin ((E-0+1)-(D-B)+1)×Fin ((E-0+1)-(D-B)+1):=
      (⟨u.1.val,by have:=u.1.isLt;omega⟩,⟨u.2.val,by have:=u.2.isLt;omega⟩)
     have hu':u'∈(O (by omega:pC+qC+4=(E-0+1)-(D-B)+1) X).1:=(by rw[aq];exact hu);refine⟨_,ac (ac ⟨u',hu',rfl⟩),?_⟩;ext<;>(simp only[J,bG,bv,u'];split_ifs at h1 h2 ⊢<;>omega)
lemma kN (D B i:List Bool) :
 let L:=ae [] D i;let Q:=ag [] D
 let U:=ah [] B i;let r3:=ai [] B
 (assoc (o L Q U r3)).dist (cQ D B i (aI (I i) (F i))) (bg [] [] D B i)<=i.length+3+P i:=by
 intro L Q U r3;let Z:=I i;let X:=F i;let d1:=I D;let b5:=F D;let bz:=I B;let cs:=F B;let N:=o L Q U r3;have e0:L=1+Z+d1:=by simp[L,ae,Z,d1]
 have e2:Q=1+b5:=by simp[Q,ag,b5]
 have e1:U=1+X+bz:=by simp[U,ah,X,bz]
 have d6:r3=1+cs:=by simp[r3,ai,cs]
 have hN:N=L+Q+U+r3+4:=rfl;let xR:=1+Z;let yS:=L+2+b5;let H2:=L+Q+2;let zL:=H2+1;let Y:=zL+X;let H:=bg [] [] D B i;let T2:=cQ D B i (aY i);let T3:=cQ D B i (aI Z X);have A:∀e:aK N,e∈H.1↔ (e.1.val=1/\e.2.val=N-1)\/(e.1.val,e.2.val)∈ap 1 Y i\/(e.1.val,e.2.val)∈ap xR yS D\/(e.1.val=yS/\e.2.val=zL)\/(e.1.val,e.2.val)∈ap Y (N-1) B:=fun e=>by
  rw[cp];unfold bI;simp only[bi,dM,dF,add_zero,ap,bo];have hw:L+Q+U+4+F B=N-1:=by omega
  rw[hw];constructor
  . rintro ((((h03|h02)|h01)|h12)|h23)
    . left;exact⟨af Prod.fst h03,af Prod.snd h03⟩
    . right;left;exact h02
    . right;right;left;exact h01
    . right;right;right;left;exact⟨af Prod.fst h12,af Prod.snd h12⟩
    . right;right;right;right;exact h23
  . rintro (⟨h1,h2⟩|h02|h01|⟨h1,h2⟩|h23)
    . left;left;left;left;exact al h1 h2
    . left;left;left;right;exact h02
    . left;left;right;exact h01
    . left;right;exact al h1 h2
    . right;exact h23
 have a6:∀e:aK N,e∈T2.1->(e.1.val=0/\e.2.val=Y)\/(e.1.val=xR/\e.2.val=H2)\/(e.1.val,e.2.val)∈ap 1 Y i\/(e.1.val,e.2.val)∈ap xR yS D\/(e.1.val,e.2.val)∈ap Y (N-1) B:=fun e he=>by
  rcases (gE D B i (aY i) e).mp he with h|h|h|h|⟨u,hu,h1,h2⟩
  . left;exact h
  . right;left;exact h
  . right;right;right;left;exact h
  . right;right;right;right;exact h
  . right;right;left;rw[bX] at hu;obtain⟨s,r,b7,hp⟩:=(a8 1 (Z+X+3) i (by omega) _).mp hu;have e3:F i=F s+F r:=(by rw[b7,aT]);have d5:I i=I s+I r:=(by rw[b7,aX]);have c0:=af Prod.fst hp;have d0:=af Prod.snd hp;rw[a8 1 Y i (by omega)];exact⟨s,r,b7,al (by split_ifs at h1<;>omega) (by split_ifs at h2<;>omega)⟩
 let G:aK N:=(⟨1,by omega⟩,⟨N-1,by omega⟩)
 let C:aK N:=(⟨0,by omega⟩,⟨Y,by omega⟩)
 have d2:IsDiag N C:=⟨by dsimp only[C];omega,by rintro⟨_,h⟩;dsimp only[C] at h;omega⟩
 have K:G∈H.1:=(A G).mpr (ab ⟨rfl,rfl⟩);have V:C∉H.1:=fun hm=>by
  rcases (A C).mp hm with ⟨h1,_⟩|h02|h01|⟨h1,_⟩|h23
  . dsimp only[C] at h1;omega
  . have:=aD (by omega) h02;dsimp only[C] at this;omega
  . have:=aD (by omega) h01;dsimp only[C] at this;omega
  . dsimp only[C] at h1;omega
  . have:=aD (by omega) h23;dsimp only[C] at this;omega
 let T1:Tri N:=
  dd (by omega) (insert C (H.1.erase G)) (fun d hd=>by
    rcases aQ.mp hd with rfl|hd'
    . exact d2
    . exact H.2.1 d (dp hd'))
   (fun a ha b hb a5=>by
    have a4:∀e∈H.1.erase G,¬Crosses C e:=fun e he h=>by
     obtain⟨T,d3⟩:=cr.mp he;have he':=(A e).mp d3;rcases h with ⟨c1,c2,c3⟩|⟨c1,c2,c3⟩<;>simp only[au,C] at c1 c2 c3
     . rcases he' with ⟨h1,h2⟩|h02|h01|⟨h1,h2⟩|h23
       . exact T (al (ad h1) (ad h2))
       . have:=aD (by omega) h02;omega
       . have:=aD (by omega) h01;omega
       . omega
       . have:=aD (by omega) h23;omega
     . omega
    rcases aQ.mp ha with rfl|ha'<;>rcases aQ.mp hb with rfl|hb'
    . exact be a5 (by intro h;rcases h with ⟨c1,_,_⟩|⟨c1,_,_⟩<;>simp at c1)
    . exact a4 b hb' a5
    . exact a4 a ha' (by rcases a5 with h|h;exact ac h;exact ab h)
    . exact H.2.2.1 a (dp ha') b (dp hb') a5)
   (by
       rw[card_insert_of_notMem (fun h=>V (dp h)),card_erase_of_mem K,cV (by unfold o;omega) H];dsimp only[N,o];omega)
 have b6:(assoc N).Adj H T1:=dH (by omega) K (by simp only[T1,dd,aQ,cr,not_or];exact⟨by intro h;have:=aB h;dsimp only[G,C] at this;omega,fun h=>h.1 rfl⟩) (fun e he T=>ca (cr.mpr ⟨T,he⟩))
 have b4:(assoc N).Adj T2 T1:=by
  let E:aK N:=(⟨xR,by omega⟩,⟨H2,by omega⟩)
  refine dH (by omega) (d:=E) ((gE D B i (aY i) E).mpr (ac (ab ⟨rfl,rfl⟩))) ?_ ?_
  . intro hm;simp only[T1,dd,aQ,cr] at hm;rcases hm with h1|⟨_,hm0⟩
    . have:=aB h1;dsimp only[E,C] at this;omega
    . rcases (A E).mp hm0 with ⟨h1,h2⟩|h02|h01|⟨h1,_⟩|h23
      . dsimp only[E] at h1 h2;omega
      . have:=aD (by omega) h02;dsimp only[E] at this;omega
      . have:=aD (by omega) h01;dsimp only[E] at this;omega
      . dsimp only[E] at h1;omega
      . have:=aD (by omega) h23;dsimp only[E] at this;omega
  . intro e he T;simp only[T1,dd,aQ,cr];rcases a6 e he with ⟨h1,h2⟩|⟨h1,h2⟩|h02|h01|h23
    . left;ext<;>dsimp only[C]<;>omega
    . exfalso;exact T (al (ad h1) (ad h2))
    . right;refine⟨fun h=>?_,(A e).mpr (ac (ab h02))⟩
      have:=aD (by omega) h02;have h2:=aC h;dsimp only[G] at h2;omega
    . right;refine⟨fun h=>?_,(A e).mpr (ac (ac (ab h01)))⟩
      have:=aD (by omega) h01;have h2:=aC h;dsimp only[G] at h2;omega
    . right;refine⟨fun h=>?_,(A e).mpr (ac (ac (ac (ac h23))))⟩
      have:=aD (by omega) h23;have h1:=aB h;dsimp only[G] at h1;omega
 have a7:(assoc N).dist T2 H<=2:=(assoc N).dist_le (dB b4 (dB b6.symm .nil));obtain⟨wC,d4⟩:=(ci (by omega) (aI Z X) (aY i)).exists_walk_length_eq_dist;have bs:=eo (cQ D B i) (fun hadj=>
  ac (gZ (iR D B i) _ (g4 (iS D B i) _ (kE _ hadj)))) wC
 have b0:(assoc N).dist T3 T2<=i.length+1+P i:=bs.2.trans (d4▸ky i);obtain⟨p1,c0⟩:=(ci (by unfold o;omega) T3 T2).exists_walk_length_eq_dist;obtain⟨p2,d0⟩:=(ci (by unfold o;omega) T2 H).exists_walk_length_eq_dist;have b3:=(assoc N).dist_le (p1.append p2);simp only[SimpleGraph.Walk.length_append,c0,d0] at b3;dsimp only[T3,T2,H,N,Z,X,L,Q,U,r3] at b3 b0 a7 ⊢;omega
lemma fP (A B i:List Bool) (e:Fin (o (ae [] A i) (ag [] A) (ah [] B i) (ai [] B))× Fin (o (ae [] A i) (ag [] A) (ah [] B i) (ai [] B))) :
 let D:=ae [] A i;let G:=ag [] A
 let L:=ah [] B i;let K:=ai [] B
 let N:=o D G L K
 let T:=1+I i;let yS:=D+2+F A;let E:=D+G+2;let Q:=E+1+F i
 e∈(cQ A B i (aI (I i) (F i))).1↔ (e.1.val=0/\e.2.val=Q)\/(e.1.val=T/\e.2.val=E)\/(e.1.val=0/\2<=e.2.val/\e.2.val<=T)\/(e.1.val=0/\e.2.val=E)\/(e.1.val=E/\E+2<=e.2.val/\e.2.val<=Q)\/(e.1.val,e.2.val)∈ap T yS A\/(e.1.val,e.2.val)∈ap Q (N-1) B:=by
 intro D G L K N T yS E Q;let C:=I i;let H:=F i;let Y:=I A;let V:=F A;let Z:=I B;let U:=F B;have a5:D=1+C+Y:=by simp[D,ae,C,Y]
 have a6:G=1+V:=by simp[G,ag,V]
 have b0:L=1+H+Z:=by simp[L,ah,H,Z]
 have a4:K=1+U:=by simp[K,ai,U]
 have hN:N=D+G+L+K+4:=rfl;let zL:=E+1;have X:=gE A B i (aI C H) e;dsimp only at X;rw[X];constructor
 . rintro (h|h|h|h|⟨u,hu,h1,h2⟩)
   . exact ab h
   . exact ac (ab h)
   . exact ac (ac (ac (ac (ac (ab h)))))
   . exact ac (ac (ac (ac (ac (ac h)))))
   . rw[bQ] at hu;have a7:=hu.1.1;have hu2:=u.2.isLt;rcases hu.2 with ⟨ha,hb⟩|ha
     . by_cases hlt:u.2.val<=C+1
       . exact ac (ac (ab ⟨by split_ifs at h1<;>omega,by split_ifs at h2<;>omega,by split_ifs at h2<;>omega⟩))
       . exact ac (ac (ac (ab ⟨by split_ifs at h1<;>omega,by split_ifs at h2<;>omega⟩)))
     . exact ac (ac (ac (ac (ab ⟨by split_ifs at h1<;>omega,by split_ifs at h2<;>omega,by split_ifs at h2<;>omega⟩))))
 . rintro (h|h|⟨h1,h2,h3⟩|⟨h1,h2⟩|⟨h1,h2,h3⟩|h|h)
   . exact ab h
   . exact ac (ab h)
   . refine ac (ac (ac (ac ⟨(⟨0,by omega⟩,⟨e.2.val,by omega⟩),
      (bQ C H _).mpr ⟨⟨by dsimp;omega,by rintro⟨_,h⟩;dsimp only at h;omega⟩,ab ⟨rfl,by dsimp;omega⟩⟩,
      by dsimp only;split_ifs<;>omega,by dsimp only;split_ifs<;>omega⟩)))
   . refine ac (ac (ac (ac ⟨(⟨0,by omega⟩,⟨C+2,by omega⟩),
      (bQ C H _).mpr ⟨⟨by dsimp;omega,by rintro⟨_,h⟩;dsimp only at h;omega⟩,ab ⟨rfl,by dsimp;omega⟩⟩,
      by dsimp only;split_ifs<;>omega,by dsimp only;split_ifs<;>omega⟩)))
   . refine ac (ac (ac (ac ⟨(⟨C+2,by omega⟩,⟨e.2.val-zL+(C+3),by omega⟩),
      (bQ C H _).mpr ⟨⟨by dsimp;omega,by rintro⟨h,_⟩;dsimp only at h;omega⟩,ac rfl⟩,
      by dsimp only;split_ifs<;>omega,by dsimp only;split_ifs<;>omega⟩)))
   . exact ac (ac (ab h))
   . exact ac (ac (ac (ab h)))
lemma iU (i E A:List Bool) (K:IsDiag (o (ae [] i A) (ag [] i) (ah [] E A) (ai [] E)) (⟨0,by unfold o;omega⟩,⟨ae [] i A+ag [] i+2,by unfold o;omega⟩)) :
 let L:=ae [] i A;let T:=ag [] i
 let Y:=ah [] E A;let V:=ai [] E
 let N:=o L T Y V;let B:=L+T+2
 (assoc (B-0+1)).dist (bh (⟨0,by unfold N o;omega⟩:Fin N) ⟨B,by unfold N o;omega⟩ K.1 (am L T Y V)) (bh (⟨0,by unfold N o;omega⟩:Fin N) ⟨B,by unfold N o;omega⟩ K.1 (cQ i E A (aI (I A) (F A))))<=i.length+3+S i:=by
 intro L T Y V N B;let D:=I A;let qC:=F A;let G:=I i;let C:=F i;let b4:=I E;let b3:=F E;have c2:L=1+D+G:=by simp[L,ae,D,G]
 have c3:T=1+C:=by simp[T,ag,C]
 have cs:Y=1+qC+b4:=by simp[Y,ah,qC,b4]
 have c1:V=1+b3:=by simp[V,ai,b3]
 have hN:N=L+T+Y+V+4:=rfl;let xR:=1+D;let yS:=L+2+C;let zR:=B+1+qC;let T3:=cQ i E A (aI D qC);have H:=fun e=>fP i E A e;have Z:B-0+1=(D+G)+C+5:=by omega
 let TL:Tri ((D+G)+C+5):=O Z (bh (⟨0,by omega⟩:Fin N) ⟨B,by omega⟩ K.1 T3)
 have bz:O Z (bh (⟨0,by omega⟩:Fin N) ⟨B,by omega⟩ K.1 (am L T Y V))=av (D+G) C:=by
  apply aV;intro f hf;have c0:=hf;rw[aq] at hf;obtain⟨bs,U⟩:=ar hf;obtain⟨e,he,a5⟩:=an bs;rw[ed] at he;rw[bT];refine⟨(O Z _).2.1 f c0,?_⟩;have h1:f.1.val=(if e.1.val<=0 then 0 else if e.1.val<=B then e.1.val else B):=by have:=aB a5;simp only[J,bV] at this;simpa using this.symm
  have h2:f.2.val=(if e.2.val<=0 then 0 else if e.2.val<=B then e.2.val else B):=by have:=aC a5;simp only[J,bV] at this;simpa using this.symm
  have b7:=U.1;have a7:=U.2;dsimp only at b7 a7;rcases he.2 with ⟨ha,hb|hb|hb⟩|⟨ha,hb⟩|⟨ha,hb⟩<;>(split_ifs at h1<;>split_ifs at h2)
  all_goals first | (left;exact⟨by omega,by omega⟩) | (right;exact⟨by omega,by omega⟩) | (exfalso;apply a7;exact⟨by omega,by omega⟩) | omega
 have a4:∀d:Fin ((D+G)+C+5)×Fin ((D+G)+C+5),d∈TL.1↔ ((d.1.val=0/\2<=d.2.val/\d.2.val<=D+1)\/(d.1.val=D+1/\d.2.val=(D+G)+C+4)\/(d.1.val,d.2.val)∈ap (D+1) ((D+G)+C+3) i):=by
  intro d;constructor
  . intro hd;rw[aq] at hd;obtain⟨b6,Q⟩:=ar hd;obtain⟨e,he,a6⟩:=an b6;have he':=(H e).mp he;have h1:d.1.val=(if e.1.val<=0 then 0 else if e.1.val<=B then e.1.val else B):=(by have:=aB a6;simp only[J,bV] at this;simpa using this.symm);have h2:d.2.val=(if e.2.val<=0 then 0 else if e.2.val<=B then e.2.val else B):=(by have:=aC a6;simp only[J,bV] at this;simpa using this.symm);have b5:=Q.1;have X:=Q.2;dsimp only at b5 X;rcases he' with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb,hc⟩|⟨ha,hb⟩|⟨ha,hb,hc⟩|h01|h23
    . exfalso;rw[ao (by omega)] at h1;rw[aj (by omega),aj (by omega)] at h2;apply X;exact⟨by omega,by omega⟩
    . right;left;split_ifs at h1 h2<;>omega
    . left;split_ifs at h1 h2<;>omega
    . exfalso;rw[ao (by omega)] at h1;rw[aj (by omega),ao (by omega)] at h2;apply X;exact⟨by omega,by omega⟩
    . exfalso;split_ifs at h1 h2<;>omega
    . right;right;have hb:=aD (by omega) h01;have h1':d.1.val=e.1.val:=by split_ifs at h1<;>omega
      have h2':d.2.val=e.2.val:=by split_ifs at h2<;>omega
      rw[h1',h2'];convert h01 using 2<;>omega
    . exfalso;have hb:=aD (by dsimp only[o,ae,ag,ah,ai];simp;omega) h23;split_ifs at h1 h2<;>omega
  . intro hc;rw[aq];let e:aK N:=(⟨d.1.val,by have:=d.1.isLt;omega⟩,⟨d.2.val,by have:=d.2.isLt;omega⟩)
    have he:e∈T3.1:=(H e).mpr (by
        rcases hc with ⟨h1,h2,h3⟩|⟨h1,h2⟩|hL
        . right;right;left;dsimp only[e];exact⟨h1,h2,by omega⟩
        . right;left;dsimp only[e];exact⟨by omega,by omega⟩
        . right;right;right;right;right;left;dsimp only[e];convert hL using 2<;>omega)
    have b0:IsDiag (B-0+1) (⟨d.1.val,by have:=d.1.isLt;omega⟩,⟨d.2.val,by have:=d.2.isLt;omega⟩):=by
     rcases hc with ⟨h1,h2,h3⟩|⟨h1,h2⟩|hL
     . exact⟨by dsimp;omega,by rintro⟨_,h⟩;dsimp only at h;omega⟩
     . exact⟨by dsimp;omega,by rintro⟨h,_⟩;dsimp only at h;omega⟩
     . have:=aD (by omega) hL;exact⟨by dsimp;omega,by rintro⟨h,_⟩;dsimp only at h;omega⟩
    refine bd ⟨aL ⟨e,he,?_⟩,b0⟩;ext<;>(simp only[J,bV,e];split_ifs<;>omega)
 rw[←bk Z,bz];exact kM D i TL a4
lemma iV {N N' e H2':ℕ} (i:N=N') (a5:N-e=H2') (a4:2<=e) (Y:2<=H2') (B:IsDiag N (⟨0,by omega⟩,⟨e,by omega⟩)) (hd0H':IsDiag N' (⟨0,by omega⟩,⟨H2',by omega⟩)) (T:Tri N) :
 let A:=N-(e-0)+1
 let L:A=H2'-0+1:=by dsimp only[A];omega
 O L (az (A-1) (aG (⟨0,by omega⟩:Fin N) ⟨e,by omega⟩ B.1 T))=bh (⟨0,by omega⟩:Fin N') ⟨H2',by omega⟩ hd0H'.1 (O i (az (N-e) T)):=by
 intro A L;have K:∀v:Fin N,(ak (A-1) (bA (⟨0,by omega⟩:Fin N) ⟨e,by omega⟩ B.1 v)).val=(bw (⟨0,by omega⟩:Fin N') ⟨H2',by omega⟩ hd0H'.1 (Fin.cast i (ak (N-e) v))).val:=fun v=>by
  have hv:=v.isLt;simp only[ak,bm,bV,cR];by_cases h0:v.val=0
  . rw[h0];simp only[Nat.zero_le,↓reduceIte,zero_add];rw[aW (by dsimp only[A];omega),aW (by omega),aj (by omega),ao (by omega)];dsimp only[A];omega
  . by_cases hlt:v.val < e
    . rw[aj (by omega),ao hlt,zero_add,aW (by dsimp only[A];omega),
       aW (by omega),aj (by omega),aj (by omega)]
      dsimp only[A];omega
    . rw[aj (by omega),aj hlt,show v.val-(e-0-1)+(A-1)=A+(v.val-e) by dsimp only[A];omega,
       di,aW (by dsimp only[A];omega),
       show v.val+(N-e)=N+(v.val-e) by omega,di,
       aW (by omega)]
      split_ifs<;>omega
 apply aV;intro f U;have V:=U;rw[aq,cX] at U;obtain⟨u,hu,E⟩:=U;obtain⟨Q,_⟩:=ar hu;obtain⟨g,X,H⟩:=an Q;let g':Fin N'×Fin N':=(Fin.cast i (aA (N-e) g).1,Fin.cast i (aA (N-e) g).2);refine bd ⟨aL ⟨g',(aq i _ _).mpr ((cX _ _ _).mpr ⟨g,X,by ext<;>rfl⟩),?_⟩,(O L _).2.1 f V⟩
 have hu1:u.1=bA (⟨0,by omega⟩:Fin N) ⟨e,by omega⟩ B.1 g.1:=af Prod.fst H.symm
 have hu2:u.2=bA (⟨0,by omega⟩:Fin N) ⟨e,by omega⟩ B.1 g.2:=af Prod.snd H.symm
 have h1:=K g.1;have h2:=K g.2;rw[←hu1] at h1;rw[←hu2] at h2;have C:=aB E;have D:=aC E;simp only[aA,bu,cR,bb] at C D;by_cases G:(ak (N-e) g.1).val<=(ak (N-e) g.2).val
 . have hg':g'=(Fin.cast i (ak (N-e) g.1),Fin.cast i (ak (N-e) g.2)):=by
    ext<;>(simp only[g',aA,bu,cR,bb];rw[ao G])
   have Z:(bw (⟨0,by omega⟩:Fin N') ⟨H2',by omega⟩ hd0H'.1 (Fin.cast i (ak (N-e) g.1))).val<=(bw (⟨0,by omega⟩:Fin N') ⟨H2',by omega⟩ hd0H'.1 (Fin.cast i (ak (N-e) g.2))).val:=fn (⟨0,by omega⟩:Fin N') ⟨H2',by omega⟩ hd0H'.1 (by simp only[bb,cR];exact G)
   rw[hg'];ext<;>(simp only[J];split_ifs at C D<;>(dsimp only at C D;omega))
 . have hg':g'=(Fin.cast i (ak (N-e) g.2),Fin.cast i (ak (N-e) g.1)):=by
    ext<;>(simp only[g',aA,bu,cR,bb];rw[aj G])
   have Z:(bw (⟨0,by omega⟩:Fin N') ⟨H2',by omega⟩ hd0H'.1 (Fin.cast i (ak (N-e) g.2))).val<=(bw (⟨0,by omega⟩:Fin N') ⟨H2',by omega⟩ hd0H'.1 (Fin.cast i (ak (N-e) g.1))).val:=fn (⟨0,by omega⟩:Fin N') ⟨H2',by omega⟩ hd0H'.1 (by simp only[bb,cR];omega)
   rw[hg'];ext<;>(simp only[J];split_ifs at C D<;>(dsimp only at C D;omega))
lemma kO (B A i:List Bool) (hN:o (ae [] B i) (ag [] B) (ah [] A i) (ai [] A)=o (ae [] A (i.reverse.map (!·))) (ag [] A) (ah [] B (i.reverse.map (!·))) (ai [] B)) :
 let H:=ae [] B i;let K:=ag [] B
 let Y:=ah [] A i;let T:=ai [] A
 let N:=o H K Y T;let D:=H+K+2;let W02':=i.reverse.map (!·)
 O hN (az (N-D) (cQ B A i (aI (I i) (F i))))=cQ A B W02' (aI (I W02') (F W02')):=by
 intro H K Y T N D W02';let pC:=I i;let qC:=F i;let a6:=I B;let a5:=F B;let a7:=I A;let a4:=F A;have hF02':I (i.reverse.map (!·))=qC:=by dsimp only[qC];rw[cc,dA]
 have hT02':F (i.reverse.map (!·))=pC:=by dsimp only[pC];rw[b9,dk]
 have bs:H=1+pC+a6:=by simp[H,ae,pC,a6]
 have bz:K=1+a5:=by simp[K,ag,a5]
 have c0:Y=1+qC+a7:=by simp[Y,ah,qC,a7]
 have b7:T=1+a4:=by simp[T,ai,a4]
 have b6:N=H+K+Y+T+4:=rfl;let k:=N-D;have Q:∀v:Fin N,(ak k v).val=if v.val < D then v.val+k else v.val-D:=fun v=>by
  have hv:=v.isLt;simp only[ak];split_ifs with h
  . rw[aW (by omega)]
  . rw[show v.val+k=N+(v.val-D) by omega,di,aW (by omega)]
 apply aV;intro f hf;rw[aq,cX] at hf;obtain⟨e,he,U⟩:=hf;have he':=(fP B A i e).mp he;refine (fP A B W02' f).mpr ?_;have E:f.1.val=(aA k e).1.val:=(aB U).symm;have G:f.2.val=(aA k e).2.val:=(aC U).symm;have V:=Q e.1;have Z:=Q e.2;unfold aA bu at E G;have C:(f.1.val=(if e.1.val < D then e.1.val+k else e.1.val-D)/\f.2.val=(if e.2.val < D then e.2.val+k else e.2.val-D)/\f.1.val<=f.2.val)\/(f.1.val=(if e.2.val < D then e.2.val+k else e.2.val-D)/\f.2.val=(if e.1.val < D then e.1.val+k else e.1.val-D)/\f.1.val < f.2.val):=by
  by_cases h:ak k e.1<=ak k e.2
  . left;rw[ao h] at E G;dsimp only at E G;simp only[bb] at h;simp only[V,Z] at E G h;exact⟨E,G,by omega⟩
  . right;rw[aj h] at E G;dsimp only at E G;simp only[bb] at h;simp only[V,Z] at E G h;exact⟨E,G,by omega⟩
 clear U E G V Z Q he;have b4:I []=0:=rfl;have b0:F []=0:=rfl;dsimp only[W02',o,ae,ag,ah,ai] at he' ⊢;simp only[b4,b0,hF02',hT02'] at he' ⊢;rcases he' with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb,hc⟩|⟨ha,hb⟩|⟨ha,hb,hc⟩|h01|h23
 . right;left;rcases C with ⟨h1,h2,_⟩|⟨h1,h2,_⟩<;>(split_ifs at h1 h2<;>omega)
 . left;rcases C with ⟨h1,h2,_⟩|⟨h1,h2,_⟩<;>(split_ifs at h1 h2<;>omega)
 . right;right;right;right;left;rcases C with ⟨h1,h2,_⟩|⟨h1,h2,_⟩<;>(split_ifs at h1 h2<;>omega)
 . right;right;right;left;rcases C with ⟨h1,h2,_⟩|⟨h1,h2,_⟩<;>(split_ifs at h1 h2<;>omega)
 . right;right;left;rcases C with ⟨h1,h2,_⟩|⟨h1,h2,_⟩<;>(split_ifs at h1 h2<;>omega)
 . right;right;right;right;right;right;have hb:=aD (by omega) h01;obtain⟨u,v,X,L⟩:=(a8 _ _ B (by omega) _).mp h01;have b5:=af Prod.fst L;have b3:=af Prod.snd L;have h12:f.1.val=e.1.val+k/\f.2.val=e.2.val+k:=by rcases C with ⟨h1,h2,_⟩|⟨h1,h2,_⟩<;>(split_ifs at h1 h2<;>omega)
   rw[a8 _ _ B (by omega)];exact⟨u,v,X,al (by omega) (by omega)⟩
 . right;right;right;right;right;left;have hb:=aD (by omega) h23;obtain⟨u,v,X,L⟩:=(a8 _ _ A (by omega) _).mp h23;have b5:=af Prod.fst L;have b3:=af Prod.snd L;have h12:f.1.val=e.1.val-D/\f.2.val=e.2.val-D:=by rcases C with ⟨h1,h2,_⟩|⟨h1,h2,_⟩<;>(split_ifs at h1 h2<;>omega)
   rw[a8 _ _ A (by omega)];exact⟨u,v,X,al (by omega) (by omega)⟩
lemma kP (A e i:List Bool) (C:IsDiag (o (ae [] A i) (ag [] A) (ah [] e i) (ai [] e)) (⟨0,by unfold o;omega⟩,⟨ae [] A i+ag [] A+2,by unfold o;omega⟩)) :
 let D:=ae [] A i;let E:=ag [] A
 let H:=ah [] e i;let G:=ai [] e
 let N:=o D E H G;let B:=D+E+2
 (assoc (N-(B-0)+1)).dist (aG (⟨0,by unfold N o;omega⟩:Fin N) ⟨B,by unfold N o;omega⟩ C.1 (am D E H G)) (aG (⟨0,by unfold N o;omega⟩:Fin N) ⟨B,by unfold N o;omega⟩ C.1 (cQ A e i (aI (I i) (F i))))<=e.length+3+S e:=by
 intro D E H G N B;let W02':=i.reverse.map (!·);have hF02':I W02'=F i:=by dsimp only[W02'];rw[cc,dA]
 have hT02':F W02'=I i:=by dsimp only[W02'];rw[b9,dk]
 obtain⟨U,K,_⟩:=gD [] [] A e i;dsimp only[List.reverse_nil,List.map_nil] at U K;have hN':N=o (ae [] e W02') (ag [] e) (ah [] A W02') (ai [] A):=U;have hR180':O hN' (az (N-B) (am D E H G))=am (ae [] e W02') (ag [] e) (ah [] A W02') (ai [] A):=K;have L:=kO A e i hN';let H2':=ae [] e W02'+ag [] e+2;have Y:I []=0:=rfl;have V:F []=0:=rfl;have Q:N-B=H2':=by dsimp only[N,o,B,H2',D,E,H,G,ae,ag,ah,ai];simp only[Y,V,hF02',hT02'];omega
 have hd0H':IsDiag (o (ae [] e W02') (ag [] e) (ah [] A W02') (ai [] A)) (⟨0,by unfold o;omega⟩,⟨H2',by unfold o;omega⟩):=⟨by dsimp only[H2'];omega,by rintro⟨_,h⟩;dsimp only[H2',o,ah,ai] at h;omega⟩
 have Z:N-(B-0)+1=H2'-0+1:=by omega
 have T:=iV hN' Q (by dsimp only[B];omega) (by dsimp only[H2'];omega) C hd0H' (am D E H G);have X:=iV hN' Q (by dsimp only[B];omega) (by dsimp only[H2'];omega) C hd0H' (cQ A e i (aI (I i) (F i)));have hd1:=bk Z (az (N-(B-0)+1-1) (aG (⟨0,by unfold N o;omega⟩:Fin N) ⟨B,by unfold N o;omega⟩ C.1 (am D E H G))) (az (N-(B-0)+1-1) (aG (⟨0,by unfold N o;omega⟩:Fin N) ⟨B,by unfold N o;omega⟩ C.1 (cQ A e i (aI (I i) (F i)))))
 rw[eu,T,X,hR180',L] at hd1;rw[←hd1];exact iU e A W02' hd0H'
lemma kQ (A i e:List Bool) :
 let E:=ae [] A e;let G:=ag [] A
 let C:=ah [] i e;let D:=ai [] i
 (assoc (o E G C D)).dist (am E G C D) (cQ A i e (aI (I e) (F e)))<=(A.length+3+S A)+(i.length+3+S i):=by
 intro E G C D;let N:=o E G C D;let H:=E+G+2;have B:IsDiag N (⟨0,by unfold N o;omega⟩,⟨H,by unfold N o;omega⟩):=⟨by dsimp only[H];omega,by rintro⟨_,h⟩;dsimp only[H,N,o,C,D,ah,ai] at h;omega⟩
 have K:=dJ B (am E G C D) (cQ A i e (aI (I e) (F e))) ((ed _).mpr ⟨B,ab ⟨rfl,ac (ab rfl)⟩⟩) ((fP A i e _).mpr (ac (ac (ac (ab ⟨rfl,rfl⟩)))));have hL:=iU A i e B;have hR:=kP A i e B;dsimp only[N,H,E,G,C,D] at K hL hR ⊢;omega
lemma kR (A i e:List Bool) :
 let C:=ae [] A e
 let D:=ag [] A
 let G:=ah [] i e
 let E:=ai [] i
 (assoc (o C D G E)).dist (am C D G E) (bg [] [] A i e)<=(C+D+G+E+1)+P e+S A+S i+4:=by
 intro C D G E;let N:=o C D G E;let H:=cQ A i e (aI (I e) (F e));let L:=bg [] [] A i e;have h1:=kQ A i e;have h2:=kN A i e;obtain⟨Y,Q⟩:=(ci (by dsimp only[N,o];omega) (am C D G E) H).exists_walk_length_eq_dist;obtain⟨V,K⟩:=(ci (by dsimp only[N,o];omega) H L).exists_walk_length_eq_dist;have B:=(assoc N).dist_le (Y.append V);simp only[SimpleGraph.Walk.length_append,Q,K] at B;have T:=bS e;have U:=bS A;have X:=bS i;dsimp only[L,H,N,C,D,G,E,ae,ag,ah,ai] at B h1 h2 ⊢;simp only[dM,dF] at B h1 h2 ⊢;omega
lemma gF (C i B A e:List Bool) :
 let D:=ae C B e
 let E:=ag i B
 let H:=ah i A e
 let G:=ai C A
 (assoc (o D E H G)).dist (am D E H G) (bg C i B A e)<=(D+E+H+G+1)+P e+S B+S A+4:=by
 intro D E H G;have h1:=iQ C i B A e;have h2:=kL [] i B A e;have h3:=iQ (i.reverse.map (!·)) [] A B (e.reverse.map (!·));have Q:=kR A B (e.reverse.map (!·));dsimp only at h2;simp only[List.reverse_nil] at h2;dsimp only[List.map] at h2;have V:=iz e;have N:(i.reverse.map (!·)).length=i.length:=by simp
 have K:I (e.reverse.map (!·))=F e:=by rw[cc,dA]
 have L:F (e.reverse.map (!·))=I e:=by rw[b9,dk]
 have U:=bS C;have T:=bS i;dsimp only[D,E,H,G,ae,ag,ah,ai] at h1 h2 h3 Q ⊢;simp only[dM,dF,K,L] at h1 h2 h3 Q;omega
section
open Classical
noncomputable def cY:ℕ->ℕ->bf bl
 | 0,0=>{[]}
 | 0,_+1=>∅
 | k+1,g=>
  (range g).biUnion fun j=>
   letI:Finite (Tri (j+2)):=ek (j+2)
   letI:Fintype (Tri (j+2)):=Fintype.ofFinite _
   (univ:bf (Tri (j+2))).biUnion fun P=>
    (cY k (g-1-j)).image fun C=>⟨j,P⟩::C
lemma ew:∀{k g:ℕ} {C:bl},C∈cY k g↔C.length=k/\aH C=g
 | 0,0,C=>by
  simp only[cY,bo]
  cases C with
  | nil=>simp
  | cons _ _=>simp
 | 0,g+1,C=>by
  simp only[cY,bE,false_iff]
  rintro⟨hl,e⟩
  cases C with
  | nil=>simp at e
  | cons _ _=>simp at hl
 | k+1,g,C=>by
  simp only[cY,mem_biUnion,bq,bp,true_and,bc]
  constructor
  . rintro⟨j,A,P,C',i,rfl⟩
    obtain⟨hl,e⟩:=ew.mp i
    exact⟨by simp[hl],by simp[e];omega⟩
  . rintro⟨hl,e⟩
    cases C with
    | nil=>simp at hl
    | cons s C'=>
     rcases s with ⟨j,P⟩
     simp only[bY,dU] at hl e
     exact⟨j,by omega,P,C',ew.mpr ⟨by omega,by omega⟩,rfl⟩
lemma gG:∀(k g:ℕ),(cY k g).card=aM k g
 | 0,0=>by simp[cY,aM]
 | 0,g+1=>by simp[cY,aM]
 | k+1,g=>by
  rw[cY,aM,card_biUnion]
  . refine sum_congr rfl fun j _=>?_
    letI:Finite (Tri (j+2)):=ek (j+2)
    letI:Fintype (Tri (j+2)):=Fintype.ofFinite _
    rw[card_biUnion]
    . simp only[cM _ (fun _ _ h=>(List.cons.inj h).2),
       gG k (g-1-j),sum_const,card_univ,smul_eq_mul]
      rw[←Nat.card_eq_fintype_card,f9 j]
    . intro B _ E _ e
      refine dg.mpr fun C h1 h2=>?_
      obtain⟨_,_,rfl⟩:=an h1
      obtain⟨_,_,h⟩:=an h2
      have i:=(List.cons.inj h).1
      exact e (eq_of_heq (Sigma.mk.inj i).2).symm
  . intro D _ A _ e
    refine dg.mpr fun C h1 h2=>?_
    simp only[mem_biUnion,bp,true_and,bc] at h1 h2
    obtain⟨_,_,_,rfl⟩:=h1
    obtain⟨_,_,_,h⟩:=h2
    exact e (Sigma.mk.inj (List.cons.inj h).1).1.symm
lemma fQ {n:ℕ} [Fintype (Tri n)] (e:3<=n) (R:Tri n) (d:ℕ) :s n R d=((univ:bf (Tri n)).filter (fun U=>(assoc n).dist R U=d)).card:=by unfold s;rw[←Set.ncard_coe_finset];congr 1;ext U;simp only[Set.mem_setOf_eq,mem_coe,bD,bp,true_and,and_iff_right_iff_imp];intro _;exact ci e R U
lemma kS (m0 m1 m2 m3 d:ℕ) :s (o m3 m2 m1 m0) (am m3 m2 m1 m0) d=s (o m0 m1 m2 m3) (am m0 m1 m2 m3) d:=by
 haveI:Finite (Tri (o m3 m2 m1 m0)):=ek _
 haveI:Fintype (Tri (o m3 m2 m1 m0)):=Fintype.ofFinite _
 haveI:Finite (Tri (o m0 m1 m2 m3)):=ek _
 haveI:Fintype (Tri (o m0 m1 m2 m3)):=Fintype.ofFinite _
 rw[fQ (by unfold o;omega),fQ (by unfold o;omega)];have e:o m3 m2 m1 m0=o m0 m1 m2 m3:=by unfold o;omega
 refine card_bij (fun U _=>O e (bn U)) ?_ ?_ ?_
 . intro U i;simp only[bD,bp,true_and] at i ⊢;rw[←gd m3 m2 m1 m0,bk e,ft,i]
 . intro A _ B _ C;have h1:bn A=bn B:=by
    have:=af (O e.symm) C
    rwa[ba,ce,ba,ce] at this
   have h2:=af bn h1;rwa[dK,dK] at h2
 . intro V D;simp only[bD,bp,true_and] at D;let U:Tri (o m3 m2 m1 m0):=bn (O e.symm V);refine⟨U,bd ⟨bp _,?_⟩,?_⟩
   . have h1:=bk e (bn (am m3 m2 m1 m0)) (bn U);rw[gd m3 m2 m1 m0,ft] at h1;have i:O e (bn U)=V:=(by dsimp only[U];rw[dK,ba,ce]);rw[i] at h1;omega
   . dsimp only[U];rw[dK,ba,ce]
lemma eP {a0 a1 a2 a3 i b1 b2 e:ℕ} (h0:a0=i) (h1:a1=b1) (h2:a2=b2) (h3:a3=e) :O (by rw[h0,h1,h2,h3]) (am a0 a1 a2 a3)=am i b1 b2 e:=by subst h0;subst h1;subst h2;subst h3;exact ce _
lemma kT {m n:ℕ} (h:m=n) {X Y:Tri m} (e:O h X=O h Y):X=Y:=by subst h;simpa[ce] using e
lemma iW {a0 a1 a2 a3 D b1 b2 E M:ℕ} (h0:a0=D) (h1:a1=b1) (h2:a2=b2) (h3:a3=E) (A e C i:bl) (U:A.length+1<=a0) (K:e.length+1<=a1) (X:C.length+1<=a2) (L:i.length+1<=a3) (Y:A.length+1<=D) (H:e.length+1<=b1) (Z:C.length+1<=b2) (V:i.length+1<=E) (N:o (a0+aa A) (a1+aa e) (a2+aa C) (a3+aa i)=M) (Q:o (D+aa A) (b1+aa e) (b2+aa C) (E+aa i)=M) (B:Tri (o a0 a1 a2 a3)) (T:Tri (o D b1 b2 E)) (G:O (by rw[h0,h1,h2,h3]) B=T) :O N (co A e C i U K X L B)=O Q (co A e C i Y H Z V T):=by subst h0;subst h1;subst h2;subst h3;rw[ce] at G;subst G;rfl
lemma kU {a0 a1 a2 a3 H b1 b2 K:ℕ} (h0:a0=H) (h1:a1=b1) (h2:a2=b2) (h3:a3=K) (B e C i D A E G:bl) (hl0:B.length+1=a0) (hl1:e.length+1=a1) (hl2:C.length+1=a2) (hl3:i.length+1=a3) (Q:D.length+1=H) (T:A.length+1=b1) (U:E.length+1=b2) (V:G.length+1=K) (hs0:aH B=aH D) (hs1:aH e=aH A) (hs2:aH C=aH E) (hs3:aH i=aH G) (L:Tri (o a0 a1 a2 a3)) (N:Tri (o H b1 b2 K)) (Z:dL a0 a1 a2 a3 L) (Y:dL H b1 b2 K N) (X:o (a0+aa B) (a1+aa e) (a2+aa C) (a3+aa i)=o (H+aa D) (b1+aa A) (b2+aa E) (K+aa G)) (a4:O X (co B e C i (by omega) (by omega) (by omega) (by omega) L)=co D A E G (by omega) (by omega) (by omega) (by omega) N) :O (by rw[h0,h1,h2,h3]) L=N/\B=D/\e=A/\C=E/\i=G:=by subst h0;subst h1;subst h2;subst h3;obtain⟨c0,c1,c2,c3,hB⟩:=kg B e C i D A E G hl0 hl1 hl2 hl3 Q T U V hs0 hs1 hs2 hs3 L N Z.2 Y.2 X a4;exact⟨by simpa[ce] using hB,c0,c1,c2,c3⟩
lemma iX (m0 m1 m2 m3 H L:ℕ) {z0 z a0 a1 a2 a3:ℝ} (hk:0 < z0) (hz:1<=z) (V:0 < a0) (b5:a0<=1/2) (X:0 < a1) (a6:a1<=1/2) (U:0 < a2) (ha2':a2<=1/2) (Y:0 < a3) (b4:a3<=1/2) (h4:1<=2*z*a2) (h8:0 < 1/2-2*z*a0*a2) (e0:z*(a0*a1*((1-a0)⁻¹+(1-a1)⁻¹)) < 1) (d6:z*(a2*a3*((1-a2)⁻¹+(1-a3)⁻¹)) < 1) (h03:a0+a3 < 1) (h12:a1+a2 < 1) :(∑C∈aJ L,∑B∈aJ L,∑i∈aJ L,∑e∈aJ L,∑A∈aJ L,if H<=P A+S i+S e+12 then ((aM (ae C i A-1) (m0+1)*aM (ag B i-1) (m1+1)*aM (ah B e A-1) (m2+1)*aM (ai C e-1) (m3+1):ℕ):ℝ) else 0)*z0^H/(4:ℝ)^(m0+m1+m2+m3)<=(z0/z)^H*((4*(a0*(1-a0)))^m0)⁻¹*((4*(a1*(1-a1)))^m1)⁻¹*((4*(a2*(1-a2)))^m2)⁻¹*((4*(a3*(1-a3)))^m3)⁻¹*(z^12*(1/2-2*z*a0*a2)⁻¹*(3*(1-z*(a0*a1*((1-a0)⁻¹+(1-a1)⁻¹)))⁻¹)*(3*(1-z*(a2*a3*((1-a2)⁻¹+(1-a3)⁻¹)))⁻¹)*(1-a0-a3)⁻¹*(1-a1-a2)⁻¹*((a0*(1-a0))^2*(a1*(1-a1))^2*(a2*(1-a2))^2*(a3*(1-a3))^2)⁻¹):=by
 have G:0 < z:=lt_of_lt_of_le zero_lt_one hz;set x0:=a0*(1-a0);set x1:=a1*(1-a1);set Q:=a2*(1-a2);set K:=a3*(1-a3);have E:∀a:ℝ,0 < a->a<=1/2->0 < a*(1-a)/\a*(1-a)<=1:=fun a ha ha'=>
  ⟨by nlinarith,by nlinarith⟩
 have b6:=E a0 V b5;have Z:=E a1 X a6;have b3:=E a2 U ha2';have b0:=E a3 Y b4;have hj:0 < x0:=b6.1;have hh:0 < x1:=Z.1;have he:0 < Q:=b3.1;have hf:0 < K:=b0.1;have hg:0 < 1-a0-a3:=by linarith
 have hi:0 < 1-a1-a2:=by linarith
 have hc:0 < 1-z*(a0*a1*((1-a0)⁻¹+(1-a1)⁻¹)):=by linarith
 have hd:0 < 1-z*(a2*a3*((1-a2)⁻¹+(1-a3)⁻¹)):=by linarith
 have D:∀(x:ℝ) (m:ℕ),0 < x->x<=1->(x^(m+1))⁻¹<=(x^m)⁻¹*(x^2)⁻¹:=by
  intro x m hx Z;have d3:x^(m+2)<=x^(m+1):=by rw[pow_succ];nlinarith[pow_pos hx (m+1)]
  have h1:=inv_anti₀ (pow_pos hx (m+2)) d3;rwa[show x^(m+2)=x^m*x^2 by rw[pow_add],mul_inv] at h1
 have c2:∀C B i e A:List Bool,(if H<=P A+S i+S e+12 then ((aM (ae C i A-1) (m0+1)*aM (ag B i-1) (m1+1)*aM (ah B e A-1) (m2+1)*aM (ai C e-1) (m3+1):ℕ):ℝ) else 0)*z^H<=(z^12*(x0^m0)⁻¹*(x1^m1)⁻¹*(Q^m2)⁻¹*(K^m3)⁻¹*(x0^2*x1^2*Q^2*K^2)⁻¹)*((a0^I C*a3^F C)*(a1^I B*a2^F B)*(z^S i*a0^I i*a1^F i)*(z^S e*a2^I e*a3^F e)*(z^P A*a0^I A*a2^F A)):=by
  intro C B i e A;split_ifs with hH
  . have h7:=fr (k:=ae C i A-1) (M:=m0+1) V (by linarith);have g3:=fr (k:=ag B i-1) (M:=m1+1) X (by linarith);have e5:=fr (k:=ah B e A-1) (M:=m2+1) U (by linarith);have h6:=fr (k:=ai C e-1) (M:=m3+1) Y (by linarith);have h01:=mul_le_mul h7 g3 (by positivity) (by positivity);have cs:=mul_le_mul h01 e5 (by positivity) (by positivity);have c1:=mul_le_mul cs h6 (by positivity) (by positivity);have e4:z^H<=z^(P A+S i+S e+12):=pow_le_pow_right₀ hz hH;have e2:=mul_le_mul c1 e4 (by positivity) (by positivity);have f1:ae C i A-1=I C+I A+I i:=(by unfold ae;omega);have g0:ag B i-1=F i+I B:=(by unfold ag;omega);have f3:ah B e A-1=F B+F A+I e:=(by unfold ah;omega);have e6:ai C e-1=F e+F C:=(by unfold ai;omega);rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_mul];refine le_trans e2 ?_;have a7 :(x0^(m0+1))⁻¹*(x1^(m1+1))⁻¹*(Q^(m2+1))⁻¹*(K^(m3+1))⁻¹<=((x0^m0)⁻¹*(x1^m1)⁻¹*(Q^m2)⁻¹*(K^m3)⁻¹)*(x0^2*x1^2*Q^2*K^2)⁻¹:=by
     have i0:=D x0 m0 b6.1 b6.2;have i1:=D x1 m1 Z.1 Z.2;have i2:=D Q m2 b3.1 b3.2;have i3:=D K m3 b0.1 b0.2;have h5:=mul_le_mul i0 i1 (by positivity) (by positivity);have d5:=mul_le_mul h5 i2 (by positivity) (by positivity);have c3:=mul_le_mul d5 i3 (by positivity) (by positivity);refine le_trans c3 (le_of_eq ?_);simp only[mul_inv];ring
    have bs :a0^(ae C i A-1)*a1^(ag B i-1)*a2^(ah B e A-1)*a3^(ai C e-1)*z^(P A+S i+S e+12)=z^12*((a0^I C*a3^F C)*(a1^I B*a2^F B)*(z^S i*a0^I i*a1^F i)*(z^S e*a2^I e*a3^F e)*(z^P A*a0^I A*a2^F A)):=(by rw[f1,g0,f3,e6];simp only[pow_add];ring);have fc :a0^(ae C i A-1)*(x0^(m0+1))⁻¹*(a1^(ag B i-1)*(x1^(m1+1))⁻¹)*(a2^(ah B e A-1)*(Q^(m2+1))⁻¹)*(a3^(ai C e-1)*(K^(m3+1))⁻¹)*z^(P A+S i+S e+12)=(a0^(ae C i A-1)*a1^(ag B i-1)*a2^(ah B e A-1)*a3^(ai C e-1)*z^(P A+S i+S e+12))*((x0^(m0+1))⁻¹*(x1^(m1+1))⁻¹*(Q^(m2+1))⁻¹*(K^(m3+1))⁻¹):=(by ring);rw[fc,bs];have g1:0<=z^12*((a0^I C*a3^F C)*(a1^I B*a2^F B)*(z^S i*a0^I i*a1^F i)*(z^S e*a2^I e*a3^F e)*(z^P A*a0^I A*a2^F A)):=(by positivity);refine le_trans (cA a7 g1) (le_of_eq ?_);ring
  . simp only[zero_mul];positivity
 set N:=z^12*(x0^m0)⁻¹*(x1^m1)⁻¹*(Q^m2)⁻¹*(K^m3)⁻¹*(x0^2*x1^2*Q^2*K^2)⁻¹;have a5 :(∑C∈aJ L,∑B∈aJ L,∑i∈aJ L,∑e∈aJ L,∑A∈aJ L,if H<=P A+S i+S e+12 then ((aM (ae C i A-1) (m0+1)*aM (ag B i-1) (m1+1)*aM (ah B e A-1) (m2+1)*aM (ai C e-1) (m3+1):ℕ):ℝ) else 0)*z^H<=N*((∑C∈aJ L,a0^I C*a3^F C)*(∑B∈aJ L,a1^I B*a2^F B)*(∑i∈aJ L,z^S i*a0^I i*a1^F i)*(∑e∈aJ L,z^S e*a2^I e*a3^F e)*(∑A∈aJ L,z^P A*a0^I A*a2^F A)):=by
  simp only[sum_mul];have h1:∀C∈aJ L,∀B∈aJ L,∀i∈aJ L,∀e∈aJ L,∑A∈aJ L,(if H<=P A+S i+S e+12 then _ else 0)*z^H<=∑A∈aJ L,N*((a0^I C*a3^F C)*(a1^I B*a2^F B)*(z^S i*a0^I i*a1^F i)*(z^S e*a2^I e*a3^F e)*(z^P A*a0^I A*a2^F A)):=fun C _ B _ i _ e _=>
   sum_le_sum fun A _=>c2 C B i e A
  refine le_trans (sum_le_sum fun C h3=>sum_le_sum fun B h2=>sum_le_sum fun i h1'=>
   sum_le_sum fun e h23=>h1 C h3 B h2 i h1' e h23) (le_of_eq ?_)
  simp only[←mul_sum,←sum_mul]
 have e3:=ik L V.le Y.le h03;have g2:=ik L X.le U.le h12;have f2:=il L G.le V.le b5 X.le a6 e0;have h0:=il L G.le U.le ha2' Y.le b4 d6;have gC:=kt L G V.le U.le ha2' h4 h8;have d0:=mul_le_mul e3 g2 (sum_nonneg fun _ _=>by positivity) (by positivity)
 have d2:=mul_le_mul d0 f2 (sum_nonneg fun _ _=>by positivity) (by positivity)
 have d1:=mul_le_mul d2 h0 (sum_nonneg fun _ _=>by positivity) (by positivity)
 have d4:=mul_le_mul d1 gC (sum_nonneg fun _ _=>by positivity) (by positivity)
 have bz:0<=N:=by dsimp only[N];positivity
 have c0:=le_trans a5 (cA d4 bz);have b7:0<=(z0/z)^H/(4:ℝ)^(m0+m1+m2+m3):=by positivity
 have a4:=dX c0 b7;have e1:∀T:ℝ,T*z0^H/(4:ℝ)^(m0+m1+m2+m3)=(T*z^H)*((z0/z)^H/(4:ℝ)^(m0+m1+m2+m3)):=fun T=>by
  rw[div_pow];field_simp[G.ne']
 rw[e1];refine le_trans a4 (le_of_eq ?_);dsimp only[N];simp only[pow_add,mul_pow,mul_inv,div_eq_mul_inv];ring
def iY (m0 m1 m2 m3:ℕ) (V:Tri (o (m0+2) (m1+2) (m2+2) (m3+2))):Prop:=∃(C0 C1 C2 C3:bl) (h0:aH C0=m0+1) (h1:aH C1=m1+1) (h2:aH C2=m2+1) (h3:aH C3=m3+1) (T:Tri (o (C0.length+1) (C1.length+1) (C2.length+1) (C3.length+1))),dL _ _ _ _ T/\fG _ _ _ _ T/\O (by have:=aP C0;have:=aP C1;have:=aP C2;have:=aP C3;unfold o;omega) (co C0 C1 C2 C3 aw aw aw aw T)=V
def iZ (m0 m1 m2 m3:ℕ) (V:Tri (o (m0+2) (m1+2) (m2+2) (m3+2))):Prop:=∃(C0 C1 C2 C3:bl) (h0:aH C0=m0+1) (h1:aH C1=m1+1) (h2:aH C2=m2+1) (h3:aH C3=m3+1) (T:Tri (o (C0.length+1) (C1.length+1) (C2.length+1) (C3.length+1))),dL _ _ _ _ T/\gm _ _ _ _ T/\O (by have:=aP C0;have:=aP C1;have:=aP C2;have:=aP C3;unfold o;omega) (co C0 C1 C2 C3 aw aw aw aw T)=V
lemma i4 {N:Type*} [Fintype N] [DecidableEq N] (a0 a1 a2 a3 H L:ℕ) (A:bf N) (Φ:(List Bool×List Bool×List Bool×List Bool×List Bool)->(bl×bl×bl×bl)->N) (a4:∀V∈A,∃E C B e i T K U Q,E∈aJ L/\C∈aJ L/\B∈aJ L/\e∈aJ L/\i∈aJ L/\H<=P i+S B+S e+12/\T.length=ae E B i-1/\aH T=a0+1/\K.length=ag C B-1/\aH K=a1+1/\U.length=ah C e i-1/\aH U=a2+1/\Q.length=ai E e-1/\aH Q=a3+1/\Φ (E,C,B,e,i) (T,K,U,Q)=V) :(A.card:ℝ)<=∑E∈aJ L,∑C∈aJ L,∑B∈aJ L,∑e∈aJ L,∑i∈aJ L,if H<=P i+S B+S e+12 then ((aM (ae E B i-1) (a0+1)*aM (ag C B-1) (a1+1)*aM (ah C e i-1) (a2+1)*aM (ai E e-1) (a3+1):ℕ):ℝ) else 0:=by
 let D:=aJ L×ˢaJ L×ˢaJ L×ˢaJ L×ˢaJ L;let G:(List Bool×List Bool×List Bool×List Bool×List Bool)->bf N:=fun p=>
  let E:=p.1;let C:=p.2.1;let B:=p.2.2.1;let e:=p.2.2.2.1;let i:=p.2.2.2.2;if H<=P i+S B+S e+12 then (cY (ae E B i-1) (a0+1)×ˢ cY (ag C B-1) (a1+1)×ˢ cY (ah C e i-1) (a2+1)×ˢ cY (ai E e-1) (a3+1)).image (Φ p)
  else ∅
 have Z:A⊆D.biUnion G:=by intro V a5;obtain⟨E,C,B,e,i,T,K,U,Q,h03,h12,h01,h23,h02,hH,hl0,hs0,hl1,hs1,hl2,hs2,hl3,hs3,hVeq⟩:=a4 V a5;refine mem_biUnion.mpr ⟨(E,C,B,e,i),mem_product.mpr ⟨h03,mem_product.mpr ⟨h12,mem_product.mpr ⟨h01,mem_product.mpr ⟨h23,h02⟩⟩⟩⟩,?_⟩;dsimp only[G];rw[ao hH];refine aL ⟨(T,K,U,Q),?_,hVeq⟩;simp only[mem_product,ew];exact⟨⟨hl0,hs0⟩,⟨hl1,hs1⟩,⟨hl2,hs2⟩,⟨hl3,hs3⟩⟩
 have Y:∀p,(G p).card<=if H<=P p.2.2.2.2+S p.2.2.1+S p.2.2.2.1+12 then aM (ae p.1 p.2.2.1 p.2.2.2.2-1) (a0+1)*aM (ag p.2.1 p.2.2.1-1) (a1+1)*aM (ah p.2.1 p.2.2.2.1 p.2.2.2.2-1) (a2+1)*aM (ai p.1 p.2.2.2.1-1) (a3+1) else 0:=fun p=>by
  dsimp only[G];split_ifs
  . refine card_image_le.trans ?_;simp only[card_product,gG];ring_nf;exact aw
  . simp
 have X:=((card_le_card Z).trans card_biUnion_le).trans (sum_le_sum fun p _=>Y p);have hR:(A.card:ℝ)<=((∑p∈D,if H<=P p.2.2.2.2+S p.2.2.1+S p.2.2.2.1+12 then aM (ae p.1 p.2.2.1 p.2.2.2.2-1) (a0+1)*aM (ag p.2.1 p.2.2.1-1) (a1+1)*aM (ah p.2.1 p.2.2.2.1 p.2.2.2.2-1) (a2+1)*aM (ai p.1 p.2.2.2.1-1) (a3+1) else 0:ℕ):ℝ):=by exact_mod_cast X
 simpa only[D,sum_product,Nat.cast_sum,apply_ite Nat.cast,Nat.cast_zero] using hR
lemma kV (m0 m1 m2 m3 H:ℕ) [Fintype (Tri (o (m0+2) (m1+2) (m2+2) (m3+2)))] :
 let A:=(univ:bf (Tri (o (m0+2) (m1+2) (m2+2) (m3+2)))).filter fun V=>
  (m0+m1+m2+m3)+1+H<=(assoc _).dist (am (m0+2) (m1+2) (m2+2) (m3+2)) V/\
  iY m0 m1 m2 m3 V
 let L:=m0+m1+m2+m3+8
 (A.card:ℝ)<=∑D∈aJ L,∑C∈aJ L,∑B∈aJ L,∑e∈aJ L,∑i∈aJ L,if H<=P i+S B+S e+12 then ((aM (ae D B i-1) (m0+1)*aM (ag C B-1) (m1+1)*aM (ah C e i-1) (m2+1)*aM (ai D e-1) (m3+1):ℕ):ℝ) else 0:=by
 intro A L;refine i4 m0 m1 m2 m3 H L A (fun p q=>
  let D:=p.1;let C:=p.2.1;let B:=p.2.2.1;let e:=p.2.2.2.1;let i:=p.2.2.2.2;if Z:q.1.length+1<=ae D B i/\q.2.1.length+1<=ag C B/\q.2.2.1.length+1<=ah C e i/\q.2.2.2.length+1<=ai D e/\o (ae D B i+aa q.1) (ag C B+aa q.2.1) (ah C e i+aa q.2.2.1) (ai D e+aa q.2.2.2)=o (m0+2) (m1+2) (m2+2) (m3+2) then O Z.2.2.2.2 (co q.1 q.2.1 q.2.2.1 q.2.2.2 Z.1 Z.2.1 Z.2.2.1 Z.2.2.2.1 (bg D C B e i))
  else am (m0+2) (m1+2) (m2+2) (m3+2)) ?_
 intro V b0;obtain⟨_,b4,U,K,X,Q,h0,h1,h2,h3,T,a5,h02,hVeq⟩:=ar b0;obtain⟨D,C,B,e,i,E,Y,G,N,a4⟩:=ib a5 h02;have b5:=aP U;have b6:=aP K;have b7:=aP X;have bs:=aP Q;have b3:(assoc _).dist (am (m0+2) (m1+2) (m2+2) (m3+2)) V<=(m0+m1+m2+m3)+1+P i+S B+S e+12:=by
  have hd1:=bk (by unfold o;omega:o (U.length+1+aa U) (K.length+1+aa K)
      (X.length+1+aa X) (Q.length+1+aa Q)=o (m0+2) (m1+2) (m2+2) (m3+2))
      (am _ _ _ _) (co U K X Q aw aw aw aw T)
  rw[eP (by omega) (by omega) (by omega) (by omega),hVeq,fE] at hd1;have a6:=bk (by rw[E,Y,G,N]) (am (ae D B i) (ag C B) (ah C e i) (ai D e)) (bg D C B e i);rw[eP E Y G N,a4] at a6;have a7:=gF D C B e i;dsimp only at a7;omega
 refine⟨D,C,B,e,i,U,K,X,Q,cH.mpr (by have:=bS D;dsimp only[L,ae,ai] at E N ⊢;omega),cH.mpr (by have:=bS C;dsimp only[L,ag,ah] at Y G ⊢;omega),cH.mpr (by have:=bS B;dsimp only[L,ae,ag] at E Y ⊢;omega),cH.mpr (by have:=bS e;dsimp only[L,ah,ai] at G N ⊢;omega),cH.mpr (by have:=bS i;dsimp only[L,ae,ah] at E G ⊢;omega),by omega,by omega,h0,by omega,h1,by omega,h2,by omega,h3,?_⟩
 have Z:U.length+1<=ae D B i/\K.length+1<=ag C B/\X.length+1<=ah C e i/\Q.length+1<=ai D e/\o (ae D B i+aa U) (ag C B+aa K) (ah C e i+aa X) (ai D e+aa Q)=o (m0+2) (m1+2) (m2+2) (m3+2):=⟨by omega,by omega,by omega,by omega,by unfold o;omega⟩
 dsimp only;rw[dif_pos Z,←hVeq];exact iW E Y G N U K X Q _ _ _ _ _ _ _ _ _ _ _ T a4
lemma kW (m0 m1 m2 m3 H:ℕ) [Fintype (Tri (o (m0+2) (m1+2) (m2+2) (m3+2)))] :
 let A:=(univ:bf (Tri (o (m0+2) (m1+2) (m2+2) (m3+2)))).filter fun V=>
  (m0+m1+m2+m3)+1+H<=(assoc _).dist (am (m0+2) (m1+2) (m2+2) (m3+2)) V/\
  iZ m0 m1 m2 m3 V
 let L:=m0+m1+m2+m3+8
 (A.card:ℝ)<=∑D∈aJ L,∑C∈aJ L,∑B∈aJ L,∑e∈aJ L,∑i∈aJ L,if H<=P i+S B+S e+12 then ((aM (ae D B i-1) (m3+1)*aM (ag C B-1) (m2+1)*aM (ah C e i-1) (m1+1)*aM (ai D e-1) (m0+1):ℕ):ℝ) else 0:=by
 intro A L;refine i4 m3 m2 m1 m0 H L A (fun p q=>
  let D:=p.1;let C:=p.2.1;let B:=p.2.2.1;let e:=p.2.2.2.1;let i:=p.2.2.2.2;if hc:q.2.2.2.length+1<=ai D e/\q.2.2.1.length+1<=ah C e i/\q.2.1.length+1<=ag C B/\q.1.length+1<=ae D B i/\o (ai D e+aa q.2.2.2) (ah C e i+aa q.2.2.1) (ag C B+aa q.2.1) (ae D B i+aa q.1)=o (m0+2) (m1+2) (m2+2) (m3+2) then O hc.2.2.2.2 (co q.2.2.2 q.2.2.1 q.2.1 q.1 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 (O (by unfold o;omega) (bn (bg D C B e i))))
  else am (m0+2) (m1+2) (m2+2) (m3+2)) ?_
 intro V bz;obtain⟨_,c2,N,E,Q,G,h0,h1,h2,h3,T,b4,h13,hVeq⟩:=ar bz;obtain⟨a7,b6⟩:=kn b4 h13
 let T':Tri (o (G.length+1) (Q.length+1) (E.length+1) (N.length+1)):=
  O (by unfold o;omega) (bn T)
 obtain⟨D,C,B,e,i,U,a4,Y,Z,b3⟩:=ib a7 b6;have c3:=aP N;have cs:=aP E;have d0:=aP Q;have d1:=aP G;have c1:(assoc _).dist (am (m0+2) (m1+2) (m2+2) (m3+2)) V<=(m0+m1+m2+m3)+1+P i+S B+S e+12:=by
  have hd1:=bk (by unfold o;omega:o (N.length+1+aa N) (E.length+1+aa E)
      (Q.length+1+aa Q) (G.length+1+aa G)=o (m0+2) (m1+2) (m2+2) (m3+2))
      (am _ _ _ _) (co N E Q G aw aw aw aw T)
  rw[eP (by omega) (by omega) (by omega) (by omega),hVeq,fE] at hd1;have b0:=bk (by unfold o;omega:o (N.length+1) (E.length+1) (Q.length+1) (G.length+1)=
      o (G.length+1) (Q.length+1) (E.length+1) (N.length+1)) (bn (am _ _ _ _)) (bn T)
  rw[gd,ft] at b0;have b7:=bk (by rw[U,a4,Y,Z]) (am (ae D B i) (ag C B) (ah C e i) (ai D e)) (bg D C B e i);rw[eP U a4 Y Z,b3] at b7;have bs:=gF D C B e i;dsimp only[T'] at b7 bs;omega
 refine⟨D,C,B,e,i,G,Q,E,N,cH.mpr (by have:=bS D;dsimp only[L,ae,ai] at U Z ⊢;omega),cH.mpr (by have:=bS C;dsimp only[L,ag,ah] at a4 Y ⊢;omega),cH.mpr (by have:=bS B;dsimp only[L,ae,ag] at U a4 ⊢;omega),cH.mpr (by have:=bS e;dsimp only[L,ah,ai] at Y Z ⊢;omega),cH.mpr (by have:=bS i;dsimp only[L,ae,ah] at U Y ⊢;omega),by omega,by omega,h3,by omega,h2,by omega,h1,by omega,h0,?_⟩
 have hc:N.length+1<=ai D e/\E.length+1<=ah C e i/\Q.length+1<=ag C B/\G.length+1<=ae D B i/\o (ai D e+aa N) (ah C e i+aa E) (ag C B+aa Q) (ae D B i+aa G)=o (m0+2) (m1+2) (m2+2) (m3+2):=⟨by omega,by omega,by omega,by omega,by unfold o;omega⟩
 dsimp only;rw[dif_pos hc,←hVeq];have a6:∀{a b:ℕ} (a5:a=b) (X:Tri a),bn (O a5 X)=O a5 (bn X):=by intro a b a5 X;subst a5;simp[ce]
 have b5:o (ae D B i) (ag C B) (ah C e i) (ai D e)=o (ai D e) (ah C e i) (ag C B) (ae D B i):=by unfold o;omega
 have K:o (G.length+1) (Q.length+1) (E.length+1) (N.length+1)=o (N.length+1) (E.length+1) (Q.length+1) (G.length+1):=by unfold o;omega
 have c0:O (by rw[Z,Y,a4,U]) (O b5 (bn (bg D C B e i)))=T:=by have h1:=af (fun X=>O K (bn X)) b3;change O K (bn (O _ (bg D C B e i)))=O K (bn (O _ (bn T))) at h1;rw[a6,a6,ba,ba,ce,dK] at h1;rw[ba];exact h1
 exact iW Z Y a4 U N E Q G _ _ _ _ _ _ _ _ _ _ _ T c0
lemma kX :W (o M0 M1 M2 M3) bZ (am M0 M1 M2 M3) (ay:ℝ) bU<=exp dC:=by
 haveI:Finite (Tri (o M0 M1 M2 M3)):=ek _
 haveI:Fintype (Tri (o M0 M1 M2 M3)):=Fintype.ofFinite _
 haveI:Finite (Tri (o (M0+2) (M1+2) (M2+2) (M3+2))):=ek _
 haveI:Fintype (Tri (o (M0+2) (M1+2) (M2+2) (M3+2))):=Fintype.ofFinite _
 have N:M0+M1+M2+M3=bZ:=by norm_num[M0,M1,M2,M3,bZ]
 have hm3:1<=M3:=by norm_num[M3]
 let e:=(univ:bf (Tri (o M0 M1 M2 M3))).filter fun U=>
  (assoc (o M0 M1 M2 M3)).dist (am M0 M1 M2 M3) U=bZ+1+bU
 let A:=(univ:bf (Tri (o (M0+2) (M1+2) (M2+2) (M3+2)))).filter fun V=>
  (M0+M1+M2+M3)+1+bU<=(assoc _).dist (am (M0+2) (M1+2) (M2+2) (M3+2)) V/\
  iY M0 M1 M2 M3 V
 let i:=(univ:bf (Tri (o (M0+2) (M1+2) (M2+2) (M3+2)))).filter fun V=>
  (M0+M1+M2+M3)+1+bU<=(assoc _).dist (am (M0+2) (M1+2) (M2+2) (M3+2)) V/\
  iZ M0 M1 M2 M3 V
 have G:e.card<=A.card+i.card:=by
  have Q:e.image (dj M0 M1 M2 M3 hm3)⊆A∪i:=by
   intro V hV;obtain⟨U,hU,rfl⟩:=an hV;have a6:=(ar hU).2;have D:(M0+M1+M2+M3)+1+bU<=(assoc _).dist (am (M0+2) (M1+2) (M2+2) (M3+2)) (dj M0 M1 M2 M3 hm3 U):=(by have:=jV M0 M1 M2 M3 hm3 U;omega);have K:=kf M0 M1 M2 M3 hm3 U;rcases kl _ K with ⟨C0,C1,C2,C3,h0,h1,h2,h3,T,B,hVeq⟩;rcases km B with h02|h13
   . exact bJ _ (bd ⟨bp _,D,C0,C1,C2,C3,h0,h1,h2,h3,T,B,h02,hVeq⟩)
   . exact bR _ (bd ⟨bp _,D,C0,C1,C2,C3,h0,h1,h2,h3,T,B,h13,hVeq⟩)
  calc e.card=(e.image (dj M0 M1 M2 M3 hm3)).card:=
    (cM _ (jS M0 M1 M2 M3 hm3)).symm
    _<=(A∪i).card:=card_le_card Q
    _<=A.card+i.card:=card_union_le A i
 have L:s (o M0 M1 M2 M3) (am M0 M1 M2 M3) (bZ+1+bU)=e.card:=fQ (n:=o M0 M1 M2 M3) (by unfold o M0 M1 M2 M3;omega) _ _;have a7:W (o M0 M1 M2 M3) bZ (am M0 M1 M2 M3) (ay:ℝ) bU<=(A.card:ℝ)*(ay:ℝ)^bU/(4:ℝ)^(M0+M1+M2+M3)+(i.card:ℝ)*(ay:ℝ)^bU/(4:ℝ)^(M0+M1+M2+M3):=by
  unfold W;rw[L,N,←add_div,←add_mul];have E:(e.card:ℝ)<=(A.card:ℝ)+(i.card:ℝ):=by exact_mod_cast G
  have X:(0:ℝ)<=(ay:ℝ)^bU/(4:ℝ)^bZ:=by norm_num[ay];positivity
  rw[mul_div_assoc,mul_div_assoc];exact dX E X
 have a5:(A.card:ℝ)*(ay:ℝ)^bU/(4:ℝ)^(M0+M1+M2+M3)<=exp 11267028220:=by
  have Y:=kV M0 M1 M2 M3 bU;have H:=iX M0 M1 M2 M3 bU (M0+M1+M2+M3+8) (z0:=(ay:ℝ)) (z:=(cB:ℝ)) (a0:=(c5:ℝ)) (a1:=(dq:ℝ)) (a2:=(cS:ℝ)) (a3:=(dr:ℝ)) (by norm_num[ay]) (by norm_num[cB]) (by norm_num[c5]) (by norm_num[c5]) (by norm_num[dq]) (by norm_num[dq]) (by norm_num[cS]) (by norm_num[cS]) (by norm_num[dr]) (by norm_num[dr]) (by norm_num[cB,cS]) (by norm_num[cB,c5,cS]) (by norm_num[cB,c5,dq]) (by norm_num[cB,cS,dr]) (by norm_num[c5,dr]) (by norm_num[dq,cS]);have C:=dX Y (show (0:ℝ)<=(ay:ℝ)^bU/(4:ℝ)^(M0+M1+M2+M3) by
   norm_num[ay];positivity)
  rw[←mul_div_assoc,←mul_div_assoc] at C;refine le_trans (le_trans C H) ?_;refine le_trans (le_of_eq ?_) jg;simp only[du,qQ,ax,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_inv,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]
 have a4:(i.card:ℝ)*(ay:ℝ)^bU/(4:ℝ)^(M0+M1+M2+M3)<=exp 11267028220:=by
  have Y:=kW M0 M1 M2 M3 bU;have H:=iX M3 M2 M1 M0 bU (M0+M1+M2+M3+8) (z0:=(ay:ℝ)) (z:=(cm:ℝ)) (a0:=(c6:ℝ)) (a1:=(dt:ℝ)) (a2:=(cU:ℝ)) (a3:=(ds:ℝ)) (by norm_num[ay]) (by norm_num[cm]) (by norm_num[c6]) (by norm_num[c6]) (by norm_num[dt]) (by norm_num[dt]) (by norm_num[cU]) (by norm_num[cU]) (by norm_num[ds]) (by norm_num[ds]) (by norm_num[cm,cU]) (by norm_num[cm,c6,cU]) (by norm_num[cm,c6,dt]) (by norm_num[cm,cU,ds]) (by norm_num[c6,ds]) (by norm_num[dt,cU]);have Z:M3+M2+M1+M0=M0+M1+M2+M3:=by omega
  rw[Z] at H;have C:=dX Y (show (0:ℝ)<=(ay:ℝ)^bU/(4:ℝ)^(M0+M1+M2+M3) by
   norm_num[ay];positivity)
  rw[←mul_div_assoc,←mul_div_assoc] at C;refine le_trans (le_trans C H) ?_;refine le_trans (le_of_eq ?_) jh;simp only[du,qQ,ax,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_inv,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat];ring
 linarith[ji]
lemma i5 (m0 m1 m2 m3 E N bz bs G L b0 cs Z k0 X k1 Q k2 T k3 V:ℕ) (hk:1<=N) (fc:N < E) (h0:N<=bz) (h4:E-N<=bs) (hw:1<=L) (h3:L < G) (f3:L<=b0) (h6:G-L<=cs) (mb:k0=bz+(E-N)+Z) (mc:k1=N+bs) (mg:k2=b0+(G-L)+Z) (me:k3=L+cs) (j2:k0<=X) (k4:k1<=Q) (i3:k2<=T) (m5:k3<=V) (hm0:X+1<=m0) (hm1:Q+1<=m1) (hm2:T+1<=m2) (hm3:V+1<=m3) :∃h,E+G+Z<=h/\h<=E+G+Z+4/\dI E N (E-N) bz bs G L (G-L) b0 cs Z k0 X k1 Q k2 T k3 V/5*(ay:ℝ)^(E+G+Z)/(4:ℝ)^(m0+m1+m2+m3)<=W (o m0 m1 m2 m3) (m0+m1+m2+m3) (am m0 m1 m2 m3) (ay:ℝ) h:=by
 haveI:Finite (Tri (o m0 m1 m2 m3)):=ek _
 haveI:Fintype (Tri (o m0 m1 m2 m3)):=Fintype.ofFinite _
 let Y:=eM E N bz bs×ˢeM G L b0 cs×ˢ
  cI Z×ˢcY k0 X×ˢcY k1 Q×ˢcY k2 T×ˢcY k3 V
 have d5:1<=k0:=by omega
 have e0:1<=k1:=by omega
 have e2:1<=k2:=by omega
 have d6:1<=k3:=by omega
 let C:=E+G+Z;let Φ:(List Bool×List Bool×List Bool×bl×bl×bl×bl)->
  Tri (o m0 m1 m2 m3):=fun p=>
  let d2:=p.1;let d1:=p.2.1;let d0:=p.2.2.1;let C0:=p.2.2.2.1;let C1:=p.2.2.2.2.1;let C2:=p.2.2.2.2.2.1;let C3:=p.2.2.2.2.2.2;if hc:ae [] d2 d0=k0+1/\ag [] d2=k1+1/\ah [] d1 d0=k2+1/\ai [] d1=k3+1/\C0.length=k0/\aH C0=X/\C1.length=k1/\aH C1=Q/\C2.length=k2/\aH C2=T/\C3.length=k3/\aH C3=V then
   have hj:ae [] d2 d0+aa C0=X+1:=(by have:=aP C0;omega);have hv:ag [] d2+aa C1=Q+1:=(by have:=aP C1;omega);have hl:ah [] d1 d0+aa C2=T+1:=(by have:=aP C2;omega);have hm:ai [] d1+aa C3=V+1:=by have:=aP C3;omega
   let U0:Tri (o (X+1) (Q+1) (T+1) (V+1)):=
    O (by rw[hj,hv,hl,hm]) (co C0 C1 C2 C3 (by omega) (by omega) (by omega) (by omega)
      (bg [] [] d2 d1 d0))
   O (by unfold o;omega) (eH (by omega) (by omega) (by omega) (by omega)
     (m0-(X+1)) (m1-(Q+1)) (m2-(T+1)) (m3-(V+1)) U0)
  else am m0 m1 m2 m3
 have H:∀p∈Y,ae [] p.1 p.2.2.1=k0+1/\ag [] p.1=k1+1/\ah [] p.2.1 p.2.2.1=k2+1/\ai [] p.2.1=k3+1/\p.2.2.2.1.length=k0/\aH p.2.2.2.1=X/\p.2.2.2.2.1.length=k1/\aH p.2.2.2.2.1=Q/\p.2.2.2.2.2.1.length=k2/\aH p.2.2.2.2.2.1=T/\p.2.2.2.2.2.2.length=k3/\aH p.2.2.2.2.2.2=V/\S p.1=E/\S p.2.1=G/\P p.2.2.1=Z:=by intro p hp;simp only[Y,mem_product] at hp;obtain⟨h01,h23,h02,k9,k6,ih,k7⟩:=hp;obtain⟨hn,hu,hz⟩:=ir h01;obtain⟨ht,hs,hx⟩:=ir h23;obtain⟨hg,i0,_⟩:=fK Z h02;have hq:=kv h02;obtain⟨l0,s0⟩:=ew.mp k9;obtain⟨l1,s1⟩:=ew.mp k6;obtain⟨l2,s2⟩:=ew.mp ih;obtain⟨l3,s3⟩:=ew.mp k7;refine⟨by unfold ae;simp[hg,hn];omega,by unfold ag;simp[hu];omega,by unfold ah;simp[i0,ht];omega,by unfold ai;simp[hs];omega,l0,s0,l1,s1,l2,s2,l3,s3,hz,hx,hq⟩
 have hf:Set.InjOn Φ Y:=by
  intro A h₁ e h₂ f1;have D:=H A h₁;have B:=H e h₂;dsimp only[Φ] at f1;rw[dif_pos ⟨D.1,D.2.1,D.2.2.1,D.2.2.2.1,D.2.2.2.2.1,D.2.2.2.2.2.1,D.2.2.2.2.2.2.1,D.2.2.2.2.2.2.2.1,D.2.2.2.2.2.2.2.2.1,D.2.2.2.2.2.2.2.2.2.1,D.2.2.2.2.2.2.2.2.2.2.1,D.2.2.2.2.2.2.2.2.2.2.2.1⟩,dif_pos ⟨B.1,B.2.1,B.2.2.1,B.2.2.2.1,B.2.2.2.2.1,B.2.2.2.2.2.1,B.2.2.2.2.2.2.1,B.2.2.2.2.2.2.2.1,B.2.2.2.2.2.2.2.2.1,B.2.2.2.2.2.2.2.2.2.1,B.2.2.2.2.2.2.2.2.2.2.1,B.2.2.2.2.2.2.2.2.2.2.2.1⟩] at f1;have i2:=kj _ _ _ _ _ _ _ _ (kT _ f1);have k8:=ia [] [] A.1 A.2.1 A.2.2.1;have k5:=ia [] [] e.1 e.2.1 e.2.2.1;have e4:O (by rw[D.1,D.2.1,D.2.2.1,D.2.2.2.1,←B.1,←B.2.1,←B.2.2.1,←B.2.2.2.1]) (bg [] [] A.1 A.2.1 A.2.2.1)=bg [] [] e.1 e.2.1 e.2.2.1/\A.2.2.2.1=e.2.2.2.1/\A.2.2.2.2.1=e.2.2.2.2.1/\A.2.2.2.2.2.1=e.2.2.2.2.2.1/\A.2.2.2.2.2.2=e.2.2.2.2.2.2:=by
   have f2:o (ae [] A.1 A.2.2.1+aa A.2.2.2.1) (ag [] A.1+aa A.2.2.2.2.1) (ah [] A.2.1 A.2.2.1+aa A.2.2.2.2.2.1) (ai [] A.2.1+aa A.2.2.2.2.2.2)=o (ae [] e.1 e.2.2.1+aa e.2.2.2.1) (ag [] e.1+aa e.2.2.2.2.1) (ah [] e.2.1 e.2.2.1+aa e.2.2.2.2.2.1) (ai [] e.2.1+aa e.2.2.2.2.2.2):=by
    have:=aP A.2.2.2.1;have:=aP A.2.2.2.2.1
    have:=aP A.2.2.2.2.2.1;have:=aP A.2.2.2.2.2.2
    have:=aP e.2.2.2.1;have:=aP e.2.2.2.2.1
    have:=aP e.2.2.2.2.2.1;have:=aP e.2.2.2.2.2.2
    rw[D.1,D.2.1,D.2.2.1,D.2.2.2.1,B.1,B.2.1,B.2.2.1,B.2.2.2.1];unfold o;omega
   have i1:o (X+1) (Q+1) (T+1) (V+1)=o (ae [] e.1 e.2.2.1+aa e.2.2.2.1) (ag [] e.1+aa e.2.2.2.2.1) (ah [] e.2.1 e.2.2.1+aa e.2.2.2.2.2.1) (ai [] e.2.1+aa e.2.2.2.2.2.2):=by
    have:=aP e.2.2.2.1;have:=aP e.2.2.2.2.1
    have:=aP e.2.2.2.2.2.1;have:=aP e.2.2.2.2.2.2
    rw[B.1,B.2.1,B.2.2.1,B.2.2.2.1];unfold o;omega
   have d4:O f2 (co A.2.2.2.1 A.2.2.2.2.1 A.2.2.2.2.2.1 A.2.2.2.2.2.2 (by omega) (by omega) (by omega) (by omega) (bg [] [] A.1 A.2.1 A.2.2.1))=co e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2 (by omega) (by omega) (by omega) (by omega) (bg [] [] e.1 e.2.1 e.2.2.1):=by
    have:=af (O i1) i2
    simpa[ba,ce] using this
   exact kU (by omega) (by omega) (by omega) (by omega) A.2.2.2.1 A.2.2.2.2.1 A.2.2.2.2.2.1 A.2.2.2.2.2.2 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ _ k8 k5 f2 d4
  obtain⟨hB,c0,c1,c2,c3⟩:=e4;obtain⟨_,_,he,hd,h8⟩:=ko (by omega) (by omega) (by omega) (by omega) hB;rcases A with ⟨a1,a2,a3,a4,a5,a6,a7⟩;rcases e with ⟨b1,b2,b3,b4,b5,b6,b7⟩;dsimp only at he hd h8 c0 c1 c2 c3;subst he;subst hd;subst h8;subst c0;subst c1;subst c2;subst c3;rfl
 have d3:∀p∈Y,(m0+m1+m2+m3)+1+C<=(assoc (o m0 m1 m2 m3)).dist (am m0 m1 m2 m3) (Φ p)/\(assoc (o m0 m1 m2 m3)).dist (am m0 m1 m2 m3) (Φ p)<=(m0+m1+m2+m3)+1+C+4:=by intro p hp;have K:=H p hp;have m8:=aP p.2.2.2.1;have m9:=aP p.2.2.2.2.1;have ma:=aP p.2.2.2.2.2.1;have m7:=aP p.2.2.2.2.2.2;dsimp only[Φ];rw[dif_pos ⟨K.1,K.2.1,K.2.2.1,K.2.2.2.1,K.2.2.2.2.1,K.2.2.2.2.2.1,K.2.2.2.2.2.2.1,K.2.2.2.2.2.2.2.1,K.2.2.2.2.2.2.2.2.1,K.2.2.2.2.2.2.2.2.2.1,K.2.2.2.2.2.2.2.2.2.2.1,K.2.2.2.2.2.2.2.2.2.2.2.1⟩];rw[←eP (a0:=X+1+(m0-(X+1))) (a1:=Q+1+(m1-(Q+1))) (a2:=T+1+(m2-(T+1))) (a3:=V+1+(m3-(V+1))) (by omega) (by omega) (by omega) (by omega),bk,kh,←eP (a0:=ae [] p.1 p.2.2.1+aa p.2.2.2.1) (a1:=ag [] p.1+aa p.2.2.2.2.1) (a2:=ah [] p.2.1 p.2.2.1+aa p.2.2.2.2.2.1) (a3:=ai [] p.2.1+aa p.2.2.2.2.2.2) (by omega) (by omega) (by omega) (by omega),bk,fE];have kc:=kK p.1 p.2.1 p.2.2.1;have js:=gF [] [] p.1 p.2.1 p.2.2.1;dsimp only[C] at kc js ⊢;omega
 have e1:Y.card<=∑i∈range 5,s (o m0 m1 m2 m3) (am m0 m1 m2 m3) ((m0+m1+m2+m3)+1+(C+i)):=by
  have hy:Y.image Φ⊆(range 5).biUnion fun i=>
   (univ:bf (Tri (o m0 m1 m2 m3))).filter fun U=>
    (assoc (o m0 m1 m2 m3)).dist (am m0 m1 m2 m3) U=(m0+m1+m2+m3)+1+(C+i):=by
   intro U hU;obtain⟨p,hp,rfl⟩:=an hU;obtain⟨md,mh⟩:=d3 p hp;refine mem_biUnion.mpr ⟨(assoc (o m0 m1 m2 m3)).dist (am m0 m1 m2 m3) (Φ p)-((m0+m1+m2+m3)+1+C),bq.mpr (by omega),bd ⟨bp _,by omega⟩⟩
  calc Y.card=(Y.image Φ).card:=(card_image_of_injOn hf).symm
    _<=_:=(card_le_card hy).trans card_biUnion_le
    _=∑i∈range 5,s (o m0 m1 m2 m3) (am m0 m1 m2 m3) ((m0+m1+m2+m3)+1+(C+i)):=sum_congr rfl fun i _=>(fQ (n:=o m0 m1 m2 m3) (by unfold o;omega) _ _).symm
 have m4:∃i∈range 5,(Y.card:ℝ)/5<=(s (o m0 m1 m2 m3) (am m0 m1 m2 m3) ((m0+m1+m2+m3)+1+(C+i)):ℝ):=by
  by_contra h;push Not at h;have hlt:∑i∈range 5,(s (o m0 m1 m2 m3) (am m0 m1 m2 m3) ((m0+m1+m2+m3)+1+(C+i)):ℝ) < ∑_i∈range 5,((Y.card:ℝ)/5):=sum_lt_sum_of_nonempty (by simp) h;have m6:(Y.card:ℝ)<=∑i∈range 5,(s (o m0 m1 m2 m3) (am m0 m1 m2 m3) ((m0+m1+m2+m3)+1+(C+i)):ℝ):=by exact_mod_cast e1
  simp only[sum_const,card_range,nsmul_eq_mul] at hlt;linarith
 obtain⟨i,hi,e3⟩:=m4;have mf:=bq.mp hi;have e6:(Y.card:ℝ)=dI E N (E-N) bz bs G L (G-L) b0 cs Z k0 X k1 Q k2 T k3 V:=by simp only[Y,card_product,it hk fc h0 h4,it hw h3 f3 h6,kw,gG,Nat.cast_mul,dI];rw[jL Z,fq k0 X d5 j2,fq k1 Q e0 k4,fq k2 T e2 i3,fq k3 V d6 m5];ring
 refine⟨C+i,by omega,by omega,?_⟩
 unfold W;have e5:(1:ℝ)<=(ay:ℝ):=by norm_num[ay]
 have h5:(ay:ℝ)^C<=(ay:ℝ)^(C+i):=pow_le_pow_right₀ e5 (by omega);have hh:=mul_le_mul (e6▸e3) h5 (by positivity) (by positivity);have h7:(0:ℝ) < (4:ℝ)^(m0+m1+m2+m3):=by positivity
 exact (div_le_div_iff_of_pos_right h7).mpr hh
end
theorem disproof_mo_511219:¬(type_of%@OMA.S_mo_511219.main):=by
 have E:M0+M1+M2+M3=bZ:=by norm_num[M0,M1,M2,M3,bZ]
 have e:M3+M2+M1+M0=bZ:=by norm_num[M0,M1,M2,M3,bZ]
 obtain⟨c,L,_,C⟩:=i5 M0 M1 M2 M3 3915141221 2339671822 3696617994 1676156742 183183540 63586250 66215311 234247344 1683561938 6955649331 16559999999 4015828564 4289999998 1869374539 1949999999 297833594 7199999964 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold M0;omega) (by unfold M1;omega) (by unfold M2;omega) (by unfold M3;omega);rw[E] at C;have D:exp dC < W (o M0 M1 M2 M3) bZ (am M0 M1 M2 M3) (ay:ℝ) c:=lt_of_lt_of_le jj (by simpa only[show 3915141221-2339671822=1575469399 by rfl,show 183183540-63586250=119597290 by rfl] using C)
 obtain⟨a,_,N,i⟩:=i5 M3 M2 M1 M0 1737028481 997697151 1452970410 797879904 2316805017 855828549 897578653 2615684855 1722164702 3914466442 7199999999 1795577055 1949999999 4080719823 4289999999 3471513404 16559999996 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold M3;omega) (by unfold M2;omega) (by unfold M1;omega) (by unfold M0;omega);rw[e] at i;have A:W (o M3 M2 M1 M0) bZ (am M3 M2 M1 M0) (ay:ℝ) a=W (o M0 M1 M2 M3) bZ (am M0 M1 M2 M3) (ay:ℝ) a:=by unfold W;rw[kS]
 rw[A] at i;have H:choose 1737028481 997697151=choose 1737028481 739331330:=by rw[←Nat.choose_symm (by omega:739331330<=1737028481)]
 have K:choose 2316805017 855828549=choose 2316805017 1460976468:=by rw[←Nat.choose_symm (by omega:1460976468<=2316805017)]
 have B :dI 1737028481 997697151 (1737028481-997697151) 1452970410 797879904 2316805017 855828549 (2316805017-855828549) 897578653 2615684855 1722164702 3914466442 7199999999 1795577055 1949999999 4080719823 4289999999 3471513404 16559999996=dI 2316805017 1460976468 855828549 2615684855 897578653 1737028481 739331330 997697151 797879904 1452970410 1722164702 3471513404 16559999996 4080719823 4289999999 1795577055 1949999999 3914466442 7199999999:=by
  unfold dI;rw[show 1737028481-997697151=739331330 by rfl,show 2316805017-855828549=1460976468 by rfl,H,K]
  ring
 have G:exp dC < W (o M0 M1 M2 M3) bZ (am M0 M1 M2 M3) (ay:ℝ) a:=by
  refine lt_of_lt_of_le jk ?_;rw[←B,show 2316805017+1737028481+1722164702=1737028481+2316805017+1722164702 by rfl]
  exact i
 exact jb (by unfold o M0 M1 M2 M3;omega) (am M0 M1 M2 M3) (by norm_num[ay]) (by unfold bU;omega) (by unfold bU;omega) G D kX
end Mo511219
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511219.main) := Mo511219.disproof_mo_511219
