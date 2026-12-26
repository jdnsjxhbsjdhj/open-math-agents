import OMAStatements.S_mo_348340
open OMA.S_mo_348340 CategoryTheory
namespace Burn
alias QA:=mul_assoc
alias QB:=left_ne_zero_of_mul
alias QC:=right_ne_zero_of_mul
alias QD:=Submodule.mul_mem_mul
alias QE:=MulOpposite.unop_injective
alias QF:=smul_mul_assoc
alias QG:=mul_smul_comm
alias QH:=Submodule.mem_sup_left
alias QI:=Submodule.mem_bot
alias QJ:=Submodule.smul_mem
alias QK:=Submodule.mem_sup_right
alias QL:=Submodule.mem_span_singleton_self
alias QN:=LinearMap.comp_apply
alias QO:=MulOpposite.unop_mul
alias QP:=Submodule.Quotient.mk_eq_zero
alias QQ:=Finset.sum_eq_single
alias QR:=Submodule.mem_top
alias QS:=Ideal.mul_mem_mul
alias QT:=Finset.sum_congr
alias QU:=Submodule.finrank_lt_finrank_of_lt
alias QV:=Finset.mem_univ
alias QW:=Submodule.add_mem
open MulOpposite renaming op→ QX
open MulOpposite renaming unop→ QY
open Ring renaming jacobson→ QZ
open Module renaming finrank→ Q0
open Module renaming Finite→ Q1
open LinearMap renaming ker→ Q2
open LinearMap renaming range→ Q3
open Submodule renaming span→ Q4
open Function renaming Surjective→ Q5
open LinearMap renaming mulLeft→ Q6
open LinearMap renaming mulRight→ Q7
section Trace
variable {K A:Type} [Field K][Ring A][Algebra K A]
def JL (φ:A →ₗ[K] K){m:ℕ}(f:(Fin m→ A) →ₗ[A] (Fin m→ A)):K :=∑ l,φ (f (Pi.single l 1) l)
lemma NU (φ:A →ₗ[K] K){m:ℕ}(f g:(Fin m→ A) →ₗ[A] (Fin m→ A)) :
  JL φ (f+g)=JL φ f+JL φ g:=by
 simp[JL,Finset.sum_add_distrib]
lemma P3 {m n:ℕ}(v:(Fin n→ A) →ₗ[A] (Fin m→ A))(x:Fin n→ A)(l:Fin m) :
  v x l=∑ i,x i*v (Pi.single i 1) l:=by
 have h:x=∑ i,x i•(Pi.single i 1:Fin n→ A):=by
  ext j;simp[Finset.sum_apply,Pi.single_apply]
 conv_lhs=>rw[h]
 rw[map_sum,Finset.sum_apply];refine QT rfl fun i _=>?_;rw[map_smul];rfl
lemma P4 (φ:A →ₗ[K] K)(hφ:∀a b,φ (a*b)=φ (b*a)){m n:ℕ}
  (u:(Fin m→ A) →ₗ[A] (Fin n→ A))(v:(Fin n→ A) →ₗ[A] (Fin m→ A)) :
  JL φ (v ∘ₗ u)=JL φ (u ∘ₗ v):=by
 simp only[JL,QN]
 simp_rw [P3 v (u _),P3 u (v _),map_sum]
 rw[Finset.sum_comm];exact QT rfl fun i _=>QT rfl fun l _=>hφ _ _
structure KK (φ:A →ₗ[K] K)(d:ℕ)
  (T:∀(M:Type) [AddCommGroup M][Module A M],(M →ₗ[A] M)→ K):Prop where
 add:∀(M:Type) [AddCommGroup M] [Module A M] [Q1 A M],HasProjectiveDimensionLE (ModuleCat.of A M) d → ∀f g:M →ₗ[A] M,T M (f+g)=T M f+T M g
 cyc:∀(M N:Type) [AddCommGroup M] [Module A M] [Q1 A M]
  [AddCommGroup N][Module A N][Q1 A N],HasProjectiveDimensionLE (ModuleCat.of A M) d → HasProjectiveDimensionLE (ModuleCat.of A N) d → ∀(u:M →ₗ[A] N) (v:N →ₗ[A] M),T M (v ∘ₗ u)=T N (u ∘ₗ v)
 mix:∀(M:Type) [AddCommGroup M] [Module A M] [Q1 A M],HasProjectiveDimensionLE (ModuleCat.of A M) d → ∀(m:ℕ) (u:M →ₗ[A] (Fin m→ A)) (v:(Fin m→ A) →ₗ[A] M),T M (v ∘ₗ u)=JL φ (u ∘ₗ v)
lemma KK.zero {φ:A →ₗ[K] K}{d:ℕ}
  {T:∀(M:Type) [AddCommGroup M][Module A M],(M →ₗ[A] M)→ K}(hT:KK φ d T)
  (M:Type) [AddCommGroup M][Module A M][Q1 A M]
  (hM:HasProjectiveDimensionLE (ModuleCat.of A M) d):T M 0=0:=by
 have h:=hT.add M hM 0 0;rw[add_zero]at h;exact left_eq_add.mp h
def K2 (φ:A →ₗ[K] K)(M:Type) [AddCommGroup M][Module A M](f:M →ₗ[A] M)(c:K) :
  Prop :=∃(n:ℕ) (g:(Fin n→ A) →ₗ[A] M) (h:M →ₗ[A] (Fin n→ A)),(∀x,g (h x)=x)∧c=JL φ (h ∘ₗ f ∘ₗ g)
lemma NR (φ:A →ₗ[K] K)(hφ:∀a b,φ (a*b)=φ (b*a))
  {M N:Type} [AddCommGroup M][Module A M][AddCommGroup N][Module A N]
  (u:M →ₗ[A] N)(v:N →ₗ[A] M){c c':K}(h1:K2 φ M (v ∘ₗ u) c)
  (h2:K2 φ N (u ∘ₗ v) c'):c=c':=by
 obtain⟨n,g,h,hgh,rfl⟩:=h1;obtain⟨m,g',h',hgh',rfl⟩:=h2;have e1:h ∘ₗ (v ∘ₗ u) ∘ₗ g=(h ∘ₗ v ∘ₗ g') ∘ₗ (h' ∘ₗ u ∘ₗ g) :=LinearMap.ext fun x=>by simp only[QN,hgh']
 have e2:h' ∘ₗ (u ∘ₗ v) ∘ₗ g'=(h' ∘ₗ u ∘ₗ g) ∘ₗ (h ∘ₗ v ∘ₗ g') :=LinearMap.ext fun x=>by simp only[QN,hgh]
 rw[e1,e2,P4 φ hφ]
lemma W7 (φ:A →ₗ[K] K)(hφ:∀a b,φ (a*b)=φ (b*a)) :
  ∃T:∀(M:Type) [AddCommGroup M] [Module A M],(M →ₗ[A] M)→ K,KK φ 0 T:=by
 have key:∀(M:Type) [AddCommGroup M] [Module A M] [Q1 A M],HasProjectiveDimensionLE (ModuleCat.of A M) 0 → ∃(n:ℕ) (g:(Fin n→ A) →ₗ[A] M) (h:M →ₗ[A] (Fin n→ A)),∀x,g (h x)=x:=by
  intro M _ _ _ hM;have hP:Module.Projective A M:=(IsProjective.iff_projective M).2
   ((projective_iff_hasProjectiveDimensionLE_zero _).2 hM)
  obtain⟨n,g,h,-,-,hgh⟩:=Module.Finite.exists_comp_eq_id_of_projective A M;exact⟨n,g,h,fun x=>LinearMap.congr_fun hgh x⟩
 have spec:∀(M:Type) [AddCommGroup M] [Module A M] [Q1 A M],HasProjectiveDimensionLE (ModuleCat.of A M) 0→ ∀f:M →ₗ[A] M,K2 φ M f (Classical.epsilon (K2 φ M f)):=by
  intro M _ _ _ hM f;obtain⟨n,g,h,hgh⟩:=key M hM;exact Classical.epsilon_spec (p:=K2 φ M f) ⟨_,n,g,h,hgh,rfl⟩
 refine⟨fun M _ _ f=>Classical.epsilon (K2 φ M f),?_,?_,?_⟩
 ·intro M _ _ _ hM f f';obtain⟨n,g,h,hgh⟩:=key M hM;have e:∀w:M →ₗ[A] M,Classical.epsilon (K2 φ M w)=JL φ (h ∘ₗ w ∘ₗ g) :=fun w=>NR φ hφ w LinearMap.id (spec M hM w) ⟨n,g,h,hgh,rfl⟩;simp only[e];rw[←NU];congr 1;ext x;simp
 ·intro M N _ _ _ _ _ _ hM hN u v;exact NR φ hφ u v (spec M hM _) (spec N hN _)
 ·intro M _ _ _ hM m u v;exact NR φ hφ u v (spec M hM _)
   ⟨m,LinearMap.id,LinearMap.id,fun _=>rfl,rfl⟩
def KP (φ:A →ₗ[K] K)
  (T:∀(M:Type) [AddCommGroup M][Module A M],(M →ₗ[A] M)→ K)
  (M:Type) [AddCommGroup M][Module A M](f:M →ₗ[A] M)(c:K):Prop :=∃(n:ℕ) (p:(Fin n→ A) →ₗ[A] M) (F:(Fin n→ A) →ₗ[A] (Fin n→ A))
  (F':Q2 p →ₗ[A] Q2 p),Q5 p ∧(∀x,p (F x)=f (p x))∧(∀x,(F' x:Fin n→ A)=F x) ∧c=JL φ F - T (Q2 p) F'
lemma LY {d:ℕ}{M:Type} [AddCommGroup M][Module A M]
  (hM:HasProjectiveDimensionLE (ModuleCat.of A M) (d+1)){n:ℕ}
  (p:(Fin n→ A) →ₗ[A] M)(hp:Q5 p) :
  HasProjectiveDimensionLE (ModuleCat.of A (Q2 p)) d:=by
 have hS:=LinearMap.shortExact_shortComplexKer hp;have hP:Projective (ModuleCat.of A (Fin n→ A)) :=(IsProjective.iff_projective (Fin n→ A)).1 inferInstance;exact(hS.hasProjectiveDimensionLT_X₃_iff d hP).1 hM
lemma TS [IsNoetherianRing A]{φ:A →ₗ[K] K}{d:ℕ}
  {T:∀(M:Type) [AddCommGroup M][Module A M],(M →ₗ[A] M)→ K}(hT:KK φ d T)
  {M:Type} [AddCommGroup M][Module A M]{n:ℕ}(p:(Fin n→ A) →ₗ[A] M)
  (hd:HasProjectiveDimensionLE (ModuleCat.of A (Q2 p)) d)
  (F G:(Fin n→ A) →ₗ[A] (Fin n→ A))(F' G':Q2 p →ₗ[A] Q2 p)
  (h:∀x,p (F x)=p (G x))(hF:∀x,(F' x:Fin n→ A)=F x)
  (hG:∀x,(G' x:Fin n→ A)=G x) :
  JL φ F - T (Q2 p) F'=JL φ G - T (Q2 p) G':=by
 let δ:(Fin n→ A) →ₗ[A] Q2 p:=(F - G).codRestrict (Q2 p)
  (fun x=>by simp[LinearMap.mem_ker,h])
 have e1:F=G+(Q2 p).subtype ∘ₗ δ :=LinearMap.ext fun x=>by simp[δ]
 have e2:F'=G'+δ ∘ₗ (Q2 p).subtype :=LinearMap.ext fun x=>Subtype.ext (by simp[δ,hF,hG])
 have h1:JL φ F=JL φ G+JL φ ((Q2 p).subtype ∘ₗ δ):=by rw[←NU,←e1]
 have h2:T (Q2 p) F'=T (Q2 p) G' +
   T (Q2 p) (δ ∘ₗ (Q2 p).subtype):=by
  rw[←hT.add _ hd,←e2]
 rw[h1,h2,hT.mix _ hd];ring
lemma NS [IsNoetherianRing A]{φ:A →ₗ[K] K}(hφ:∀a b,φ (a*b)=φ (b*a))
  {d:ℕ}{T:∀(M:Type) [AddCommGroup M][Module A M],(M →ₗ[A] M)→ K}
  (hT:KK φ d T){M N:Type} [AddCommGroup M][Module A M][AddCommGroup N][Module A N]
  (hM:HasProjectiveDimensionLE (ModuleCat.of A M) (d+1))
  (hN:HasProjectiveDimensionLE (ModuleCat.of A N) (d+1))
  (u:M →ₗ[A] N)(v:N →ₗ[A] M){c c':K}(h1:KP φ T M (v ∘ₗ u) c)
  (h2:KP φ T N (u ∘ₗ v) c'):c=c':=by
 obtain⟨n,p,F,F',hp,hF,hF',rfl⟩:=h1;obtain⟨m,q,G,G',hq,hG,hG',rfl⟩:=h2;obtain⟨U,hU⟩:=Module.projective_lifting_property q (u ∘ₗ p) hq;obtain⟨V,hV⟩:=Module.projective_lifting_property p (v ∘ₗ q) hp;have hU':∀x,q (U x)=u (p x):=fun x=>LinearMap.congr_fun hU x;have hV':∀x,p (V x)=v (q x):=fun x=>LinearMap.congr_fun hV x;let U':Q2 p →ₗ[A] Q2 q:=U.restrict (fun x hx=>by
  rw[LinearMap.mem_ker]at hx ⊢;rw[hU',hx,map_zero])
 let V':Q2 q →ₗ[A] Q2 p:=V.restrict (fun x hx=>by
  rw[LinearMap.mem_ker]at hx ⊢;rw[hV',hx,map_zero])
 have dp:=LY hM p hp;have dq:=LY hN q hq;rw[TS hT p dp F (V ∘ₗ U) F' (V' ∘ₗ U') (fun x=>by simp[hF,hV',hU']) hF'
   (fun x=>rfl),TS hT q dq G (U ∘ₗ V) G' (U' ∘ₗ V') (fun x=>by simp[hG,hV',hU']) hG'
   (fun x=>rfl),P4 φ hφ,hT.cyc _ _ dp dq]
lemma W8 [IsNoetherianRing A]{φ:A →ₗ[K] K}(hφ:∀a b,φ (a*b)=φ (b*a))
  {d:ℕ}{T:∀(M:Type) [AddCommGroup M][Module A M],(M →ₗ[A] M)→ K}
  (hT:KK φ d T) :
  ∃T':∀(M:Type) [AddCommGroup M] [Module A M],(M →ₗ[A] M)→ K,KK φ (d+1) T':=by
 have lift:∀(M:Type) [AddCommGroup M] [Module A M] (n:ℕ) (p:(Fin n→ A) →ₗ[A] M),Q5 p→ ∀f:M →ₗ[A] M,∃(F:(Fin n→ A) →ₗ[A] (Fin n→ A))
    (F':Q2 p →ₗ[A] Q2 p),(∀x,p (F x)=f (p x))∧(∀x,(F' x:Fin n→ A)=F x):=by
  intro M _ _ n p hp f;obtain⟨F,hF⟩:=Module.projective_lifting_property p (f ∘ₗ p) hp;have hF':∀x,p (F x)=f (p x):=fun x=>LinearMap.congr_fun hF x;exact⟨F,F.restrict (fun x hx=>by
   rw[LinearMap.mem_ker]at hx ⊢;rw[hF',hx,map_zero]),hF',fun x=>rfl⟩
 have spec:∀(M:Type) [AddCommGroup M] [Module A M] [Q1 A M],∀f:M →ₗ[A] M,KP φ T M f (Classical.epsilon (KP φ T M f)):=by
  intro M _ _ _ f;obtain⟨n,p,hp⟩:=Module.Finite.exists_fin' A M;obtain⟨F,F',hF,hF'⟩:=lift M n p hp f;exact Classical.epsilon_spec (p:=KP φ T M f) ⟨_,n,p,F,F',hp,hF,hF',rfl⟩
 refine⟨fun M _ _ f=>Classical.epsilon (KP φ T M f),?_,?_,?_⟩
 ·intro M _ _ _ hM f g;obtain⟨n,p,hp⟩:=Module.Finite.exists_fin' A M;obtain⟨F,F',hF,hF'⟩:=lift M n p hp f;obtain⟨G,G',hG,hG'⟩:=lift M n p hp g;have e:∀(w:M →ₗ[A] M) (c:K),KP φ T M w c → Classical.epsilon (KP φ T M w)=c :=fun w c hc=>NS hφ hT hM hM w LinearMap.id (spec M w) hc;rw[e f _ ⟨n,p,F,F',hp,hF,hF',rfl⟩,e g _ ⟨n,p,G,G',hp,hG,hG',rfl⟩,e (f+g) _ ⟨n,p,F+G,F'+G',hp,fun x=>by simp[hF,hG],fun x=>by simp[hF',hG'],rfl⟩,NU,hT.add _ (LY hM p hp)]
  ring
 ·intro M N _ _ _ _ _ _ hM hN u v;exact NS hφ hT hM hN u v (spec M _) (spec N _)
 ·intro M _ _ _ hM m u v;have hP:HasProjectiveDimensionLE (ModuleCat.of A (Fin m→ A)) (d+1):=by
   have:Projective (ModuleCat.of A (Fin m→ A)) :=(IsProjective.iff_projective (Fin m→ A)).1 inferInstance
   exact hasProjectiveDimensionLT_of_ge _ 1 (d+1+1) (by omega)
  have hs:Q5 (LinearMap.id:(Fin m→ A) →ₗ[A] (Fin m→ A)):=fun x=>⟨x,rfl⟩;refine NS hφ hT hM hP u v (spec M _)
   ⟨m,LinearMap.id,u ∘ₗ v,0,hs,fun x=>rfl,fun x=>?_,?_⟩
  ·have hx:(x:Fin m→ A)=0:=x.2;rw[hx,map_zero];rfl
  ·rw[hT.zero _ (LY hP _ hs),sub_zero]
lemma V6 [IsNoetherianRing A]{φ:A →ₗ[K] K}(hφ:∀a b,φ (a*b)=φ (b*a))
  (d:ℕ):∃T:∀(M:Type) [AddCommGroup M][Module A M],(M →ₗ[A] M)→ K,KK φ d T:=by
 induction d with
 | zero=>exact W7 φ hφ
 | succ d ih =>
  obtain⟨T,hT⟩:=ih;exact W8 hφ hT
end Trace
theorem PT {K A:Type} [Field K][Ring A][Algebra K A][FiniteDimensional K A]
  {d:ℕ}(hd:GlDimLE A d)(φ:A →ₗ[K] K)(hφ:∀a b,φ (a*b)=φ (b*a))
  {a:A}(ha:a∈QZ A):φ a=0:=by
 have hNoeth:IsNoetherianRing A:=IsNoetherianRing.of_finite K A;have hArt:IsArtinianRing A:=IsArtinianRing.of_finite K A;obtain⟨T,hT⟩:=V6 hφ d;let J:Ideal A:=QZ A;let r:∀k:ℕ,↥(J ^ k) →ₗ[A] ↥(J ^ (k+1)):=fun k =>
  ((LinearMap.toSpanSingleton A A a).domRestrict (J ^ k)).codRestrict (J ^ (k+1))
   (fun x=>by
    rw[Submodule.pow_succ];exact QS x.2 ha)
 let i:∀k:ℕ,↥(J ^ (k+1)) →ₗ[A] ↥(J ^ k):=fun k =>
  Submodule.inclusion (Ideal.pow_le_pow_right (Nat.le_succ k))
 have main:∀(k:ℕ) (f:↥(J ^ k) →ₗ[A] ↥(J ^ k)),(∀x,(f x:A)=x*a) → T ↥(J ^ k) f=φ a:=by
  intro k
  induction k with
  | zero =>
   intro f hf;have h1:∀x:A,x∈J ^ 0:=fun x=>by
    rw[Submodule.pow_zero,Ideal.one_eq_top]
    trivial
   let u:↥(J ^ 0) →ₗ[A] (Fin 1→ A):=LinearMap.pi fun _=>(J ^ 0).subtype;let v:(Fin 1→ A) →ₗ[A] ↥(J ^ 0) :=((LinearMap.toSpanSingleton A A a) ∘ₗ LinearMap.proj 0).codRestrict (J ^ 0)
     (fun x=>h1 _)
   have e:f=v ∘ₗ u:=LinearMap.ext fun x=>Subtype.ext (by simp[u,v,hf])
   rw[e,hT.mix _ (hd _)];simp[JL,u,v]
  | succ k ih =>
   intro f hf;have e:f=r k ∘ₗ i k:=LinearMap.ext fun x=>Subtype.ext (by simp[r,i,hf])
   rw[e,←hT.cyc _ _ (hd _) (hd _)];exact ih _ fun x=>by simp[r,i]
 obtain⟨L,hL⟩:=IsSemiprimaryRing.isNilpotent (R:=A);have hL':J ^ L=0:=hL;have h1:∀y∈J ^ L,y=0:=by
  rw[hL'];exact fun y hy=>hy
 have h0:∀x:↥(J ^ L),(x:A)=0:=fun x=>h1 _ x.2;rw[←main L 0 fun x=>by simp[h0],hT.zero _ (hd _)]
def K3 {K A:Type} [Field K][Ring A][Algebra K A](q p:A)(W:Submodule K A)
  (w₁ w₂:A)(r:ℕ):Submodule A (Fin r→ A) where
 carrier:={v|∀a:A,∃d:ℕ→ K,d 0=0∧d r=0 ∧∀k:Fin r,q*a*v k*p - (d ((k:ℕ)+1)•w₁ - d (k:ℕ)•w₂)∈W}
 zero_mem':=fun a=>⟨fun _=>0,rfl,rfl,fun k=>by simp⟩
 add_mem':=by
  intro v v' hv hv' a;obtain⟨d,h0,hr,h⟩:=hv a;obtain⟨d',h0',hr',h'⟩:=hv' a;refine⟨fun i=>d i+d' i,by simp[h0,h0'],by simp[hr,hr'],fun k=>?_⟩
  have:=W.add_mem (h k) (h' k)
  convert this using 1;simp only[Pi.add_apply,mul_add,add_mul,add_smul];abel
 smul_mem':=by
  intro b v hv a;obtain⟨d,h0,hr,h⟩:=hv (a*b);refine⟨d,h0,hr,fun k=>?_⟩
  have:=h k
  simpa only[Pi.smul_apply,smul_eq_mul,QA]using this
theorem L9 {K A:Type} [Field K][Ring A][Algebra K A]{q p:A}{W:Submodule K A}
  {w₁ w₂:A}{r:ℕ}{v:Fin r→ A}:v∈K3 q p W w₁ w₂ r ↔
  ∀a:A,∃d:ℕ→ K,d 0=0∧d r=0 ∧∀k:Fin r,q*a*v k*p - (d ((k:ℕ)+1)•w₁ - d (k:ℕ)•w₂)∈W :=Iff.rfl
theorem WH {K A:Type} [Field K][Ring A][Algebra K A]{q p:A}{W:Submodule K A}
  {w₁ w₂:A}{r:ℕ}{v:Fin r→ A}(h:∀k,v k*p=0):v∈K3 q p W w₁ w₂ r:=by
 rw[L9];intro a;refine⟨fun _=>0,rfl,rfl,fun k=>?_⟩;simp[QA,h k]
theorem W9 {K A:Type} [Field K][Ring A][Algebra K A]{q p:A}{W:Submodule K A}
  {w₁ w₂:A}{r:ℕ}(h1p:w₁*p=w₁)(h1q:q*w₁=w₁)
  (hind:∀c₁ c₂:K,c₁•w₁+c₂•w₂∈W→ c₁=0∧c₂=0){c:Fin r→ K}
  (h:(fun k=>algebraMap K A (c k))∈K3 q p W w₁ w₂ r):c=0:=by
 obtain⟨d,h0,hr,hd⟩:=L9.1 h w₁;have key:∀k:Fin r,c k=d ((k:ℕ)+1)∧d (k:ℕ)=0:=by
  intro k
  have:=hind (c k - d ((k:ℕ)+1)) (d (k:ℕ)) (by
   convert hd k using 1;have e:q*w₁*algebraMap K A (c k)*p=c k•w₁:=by rw[h1q,←Algebra.commutes,QA,h1p,←Algebra.smul_def]
   rw[e]
   module)
  exact⟨sub_eq_zero.1 this.1,this.2⟩
 funext k
 rw[(key k).1];by_cases hk:(k:ℕ)+1 < r
 ·exact(key ⟨(k:ℕ)+1,hk⟩).2
 ·have:(k:ℕ)+1=r:=by omega
  rw[this];exact hr
theorem XA {K A:Type} [Field K][Ring A][Algebra K A]{q p:A}{W:Submodule K A}
  {w₁ w₂:A}{r:ℕ}(hq:q*q=q)
  (hsq:∀x,∃c:K,q*x*q - c•q∈QZ A)
  (h1p:w₁*p=w₁)(h2p:w₂*p=w₂)(h1q:q*w₁=w₁)(h2q:q*w₂=w₂)
  (h1l:∀x∈QZ A,q*x*w₁∈W)(h2l:∀x∈QZ A,q*x*w₂∈W)
  {m m':Fin r}(hm:(m':ℕ)=m+1) :
  (Pi.single m w₁ - Pi.single m' w₂:Fin r→ A)∈K3 q p W w₁ w₂ r:=by
 rw[L9];intro a;obtain⟨c,hc⟩:=hsq a;have key:∀w:A,q*w=w→ (∀x∈QZ A,q*x*w∈W) → q*a*w - c•w∈W:=by
  intro w hw hl
  have:=hl _ hc
  convert this using 1;have e1:q*(q*a*q)*w=q*a*w:=by rw[show q*(q*a*q)*w=(q*q)*a*(q*w) by noncomm_ring,hq,hw]
  have e2:q*(c•q)*w=c•w:=by rw[QG,hq,QF,hw]
  rw[mul_sub,sub_mul,e1,e2]
 have k1:=key w₁ h1q h1l;have k2:=key w₂ h2q h2l;refine⟨fun i=>if i=(m:ℕ)+1 then c else 0,by simp,if_neg (by omega),fun k=>?_⟩
 have hk1:((k:ℕ)+1=(m:ℕ)+1)↔k=m:=by rw[Fin.ext_iff];omega
 have hk2:((k:ℕ)=(m:ℕ)+1)↔k=m':=by rw[Fin.ext_iff];omega
 simp only[hk1,hk2,Pi.sub_apply,Pi.single_apply];by_cases h1:k=m
 ·have h2:k≠m':=by
   intro h2;rw[←h1,←h2]at hm;omega
  rw[if_pos h1,if_neg h2,if_pos h1,if_neg h2,sub_zero,zero_smul,sub_zero,mul_assoc _ w₁ p,h1p];exact k1
 ·by_cases h2:k=m'
  ·rw[if_neg h1,if_pos h2,if_neg h1,if_pos h2];convert W.neg_mem k2 using 1;rw[zero_sub,mul_neg,neg_mul,QA _ w₂ p,h2p,zero_smul];abel
  ·rw[if_neg h1,if_neg h2,if_neg h1,if_neg h2];simp
theorem WI {K:Type} [Field K]{r:ℕ}(g:Fin r→ Fin r→ K)
  (h:∀m m':Fin r,(m':ℕ)=m+1→ ∃d:ℕ→ K,d 0=0∧d r=0 ∧∀l:Fin r,g m l=d ((l:ℕ)+1)∧g m' l=d (l:ℕ)) :
  ∃c:K,∀k l,g k l=if k=l then c else 0:=by
 have up:∀t:ℕ,∀k l:Fin r,(k:ℕ) < l→ (l:ℕ)+t+1=r→ g k l=0:=by
  intro t
  induction t with
  | zero =>
   intro k l hkl hl;obtain⟨d,h0,hr,hd⟩:=h k ⟨(k:ℕ)+1,by omega⟩ rfl
   rw[(hd l).1,show (l:ℕ)+1=r by omega]
   exact hr
  | succ t ih =>
   intro k l hkl hl;obtain⟨d,h0,hr,hd⟩:=h k ⟨(k:ℕ)+1,by omega⟩ rfl
   have e:=(hd ⟨(l:ℕ)+1,by omega⟩).2
   rw[(hd l).1];refine e.symm.trans (ih _ _ ?_ ?_)
   ·simpa using hkl
   ·simp only;omega
 have low:∀s:ℕ,∀k l:Fin r,(l:ℕ)=s→ (l:ℕ) < k→ g k l=0:=by
  intro s
  induction s with
  | zero =>
   intro k l hl hkl;obtain⟨d,h0,hr,hd⟩:=h ⟨(k:ℕ) - 1,by omega⟩ k (by simp only;omega)
   rw[(hd l).2,hl];exact h0
  | succ s ih =>
   intro k l hl hkl;obtain⟨d,h0,hr,hd⟩:=h ⟨(k:ℕ) - 1,by omega⟩ k (by simp only;omega)
   have e:=(hd ⟨s,by omega⟩).1
   rw[(hd l).2,hl];refine e.symm.trans (ih _ _ rfl ?_);simp only;omega
 by_cases hr0:0 < r
 ·refine⟨g ⟨0,hr0⟩ ⟨0,hr0⟩,?_⟩;have dia:∀s:ℕ,∀k:Fin r,(k:ℕ)=s→ g k k=g ⟨0,hr0⟩ ⟨0,hr0⟩:=by
   intro s
   induction s with
   | zero =>
    intro k hk
    have:k=⟨0,hr0⟩:=Fin.ext hk
    rw[this]
   | succ s ih =>
    intro k hk;obtain⟨d,h0,hr,hd⟩:=h ⟨s,by omega⟩ k hk
    have e:=(hd ⟨s,by omega⟩).1
    rw[(hd k).2,hk];exact e.symm.trans (ih _ rfl)
  intro k l;by_cases hkl:k=l
  ·rw[if_pos hkl,←hkl];exact dia _ k rfl
  ·rw[if_neg hkl];rcases lt_or_gt_of_ne (fun e=>hkl (Fin.ext e):(k:ℕ)≠l)with h1|h1
   ·exact up (r - 1 - l) k l h1 (by omega)
   ·exact low _ k l rfl h1
 ·exact⟨0,fun k=>absurd k.2 (by omega)⟩
theorem WJ {K A:Type} [Field K][Ring A][Algebra K A]{q p:A}{W:Submodule K A}
  {w₁ w₂:A}{r:ℕ}(hp:p*p=p)(hq:q*q=q)
  (hsp:∀x,∃c:K,p*x*p - c•p∈QZ A)
  (hsq:∀x,∃c:K,q*x*q - c•q∈QZ A)
  (h1p:w₁*p=w₁)(h2p:w₂*p=w₂)(h1q:q*w₁=w₁)(h2q:q*w₂=w₂)
  (h1l:∀x∈QZ A,q*x*w₁∈W)(h2l:∀x∈QZ A,q*x*w₂∈W)
  (h1r:∀x∈QZ A,w₁*x*p∈W)(h2r:∀x∈QZ A,w₂*x*p∈W)
  (hind:∀c₁ c₂:K,c₁•w₁+c₂•w₂∈W→ c₁=0∧c₂=0)
  {a:Fin r→ Fin r→ A}
  (ha:∀v∈K3 q p W w₁ w₂ r,∑ k,v k•a k∈K3 q p W w₁ w₂ r) :
  ∃c:K,∀k l:Fin r,p*a k l*p - (if k=l then c else 0)•p∈QZ A:=by
 choose g hg using fun k l=>hsp (a k l);obtain⟨c,hc⟩:=WI g (by
  intro m m' hm;obtain⟨d,h0,hr,hd⟩ :=L9.1 (ha _ (XA hq hsq h1p h2p h1q h2q h1l h2l hm)) q;refine⟨d,h0,hr,fun l=>?_⟩;have e:(∑ k,(Pi.single m w₁ - Pi.single m' w₂:Fin r→ A) k•a k) l =
    w₁*a m l - w₂*a m' l:=by
   have e0:∑ k,(Pi.single m w₁ - Pi.single m' w₂:Fin r→ A) k•a k =
     w₁•a m - w₂•a m':=by
    simp only[Pi.sub_apply,sub_smul,Finset.sum_sub_distrib,Pi.single_apply,ite_smul,zero_smul,Finset.sum_ite_eq',QV,if_true]
   rw[e0];rfl
  have key:∀(w:A) (m:Fin r),w*p=w→ (∀x∈QZ A,w*x*p∈W) → w*a m l*p - g m l•w∈W:=by
   intro w m hw hr
   have:=hr _ (hg m l)
   convert this using 1;have e1:w*(p*a m l*p)*p=w*a m l*p:=by rw[show w*(p*a m l*p)*p=(w*p)*a m l*(p*p) by noncomm_ring,hw,hp]
   have e2:w*(g m l•p)*p=g m l•w:=by rw[QG,hw,QF,hw]
   rw[mul_sub,sub_mul,e1,e2]
  have k1:=key w₁ m h1p h1r;have k2:=key w₂ m' h2p h2r;have h:=hd l;rw[e]at h;have e3:q*q*(w₁*a m l - w₂*a m' l)*p=w₁*a m l*p - w₂*a m' l*p:=by rw[hq,mul_sub,←QA,←QA,h1q,h2q,sub_mul]
  rw[e3]at h
  have:=hind (g m l - d ((l:ℕ)+1)) (d (l:ℕ) - g m' l) (by
   have:=W.sub_mem h (W.sub_mem k1 k2)
   convert this using 1
   module)
  exact⟨sub_eq_zero.1 this.1,(sub_eq_zero.1 this.2).symm⟩)
 refine⟨c,fun k l=>?_⟩;rw[←hc k l];exact hg k l
theorem TT {K A:Type} [Field K][Ring A][Algebra K A]{p:A}{r:ℕ}(hp:p*p=p)
  {N M:Submodule A (Fin r→ A)}(hz:∀v:Fin r→ A,(∀k,v k*p=0)→ v∈N)
  (hNM:N≤ M){a:Fin r→ Fin r→ A}(haM:∀k,a k∈M){c:K}(hc:c≠0)
  (h:∀k l,p*a k l*p - (if k=l then c else 0)•p∈QZ A):M=⊤:=by
 by_contra hM;obtain⟨C,hC,hMC⟩:=(eq_top_or_exists_le_coatom M).resolve_left hM;have hsum:∀v:Fin r→ A,v=∑ k,v k•(Pi.single k (1:A):Fin r→ A):=by
  intro v
  funext l
  simp[Finset.sum_apply,Pi.single_apply]
 have hJ:∀v:Fin r→ A,(∀k,v k∈QZ A)→ v∈C:=by
  intro v hv;rw[hsum v];refine C.sum_mem fun k _=>?_;have h1:=Ring.jacobson_smul_top_le A (Fin r→ A)
   (Submodule.smul_mem_smul (hv k)
    (QR (x:=(Pi.single k (1:A):Fin r→ A))))
  exact(sInf_le hC:Module.jacobson A (Fin r→ A)≤ C) h1
 have hs:∀k,(Pi.single k (1:A):Fin r→ A)∈C:=by
  intro k;have x1:(Pi.single k (1 - p):Fin r→ A)∈C:=by
   refine hMC (hNM (hz _ fun l=>?_));by_cases hl:l=k
   ·subst hl;rw[Pi.single_eq_same,sub_mul,one_mul,hp,sub_self]
   ·rw[Pi.single_eq_of_ne hl,zero_mul]
  have x2:=hJ (fun l=>p*a k l*p - (if k=l then c else 0)•p) (h k)
  have x3:(fun l=>p*a k l*p - p*a k l)∈C:=by
   refine hMC (hNM (hz _ fun l=>?_));rw[sub_mul,QA _ p p,hp,sub_self]
  have x4:p•a k∈C:=C.smul_mem _ (hMC (haM k))
  have:=C.add_mem x1 (C.smul_mem (algebraMap K A c⁻¹) (C.sub_mem (C.add_mem x3 x4) x2))
  convert this using 1
  funext l
  simp only[Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];rw[show p*a k l*p - p*a k l+p*a k l -
   (p*a k l*p - (if k=l then c else 0)•p)=(if k=l then c else 0)•p by abel,←Algebra.smul_def,smul_smul]
  by_cases hl:l=k
  ·subst hl;rw[Pi.single_eq_same,Pi.single_eq_same,if_pos rfl,inv_mul_cancel₀ hc,one_smul];abel
  ·rw[Pi.single_eq_of_ne hl,Pi.single_eq_of_ne hl,if_neg (Ne.symm hl),mul_zero,zero_smul,add_zero]
 apply hC.1;rw[eq_top_iff];intro v _;rw[hsum v];exact C.sum_mem fun k _=>C.smul_mem _ (hs k)
theorem V7 {K A:Type} [Field K][Ring A][Algebra K A][FiniteDimensional K A]
  (M:Type) [AddCommGroup M][Module A M][Q1 A M] :
  ∃B:ℕ,∀(r:ℕ) (x:Fin r→ M),(∀c:Fin r→ K,∑ k,algebraMap K A (c k)•x k=0→ c=0)→ r≤ B:=by
 let _:Module K M:=Module.compHom M (algebraMap K A)
 have:IsScalarTower K A M:=⟨fun a b m=>by
  change (a•b)•m=algebraMap K A a•(b•m);rw[Algebra.smul_def,mul_smul]⟩
 have:Q1 K M:=Module.Finite.trans A M
 refine⟨Q0 K M,fun r x hx=>?_⟩
 have:LinearIndependent K x:=by
  rw[Fintype.linearIndependent_iff];intro g hg i;exact congrFun (hx g hg) i
 simpa using this.fintype_card_le_finrank
theorem kronecker {K A:Type} [Field K][Ring A][Algebra K A][FiniteDimensional K A]
  (hrep:RepFinite A){p q:A}(hp:p*p=p)(hq:q*q=q)(hp0:p≠0)
  (hsp:∀x,∃c:K,p*x*p - c•p∈QZ A)
  (hsq:∀x,∃c:K,q*x*q - c•q∈QZ A)
  (W:Submodule K A)(hWJ:∀w∈W,w∈QZ A)(hWp:∀w∈W,w*p=w)
  (hWq:∀w∈W,q*w=w)(hWl:∀x,∀w∈W,q*x*w∈W)
  {w₁ w₂:A}(h1J:w₁∈QZ A)(h2J:w₂∈QZ A)
  (h1p:w₁*p=w₁)(h2p:w₂*p=w₂)(h1q:q*w₁=w₁)(h2q:q*w₂=w₂)
  (h1l:∀x∈QZ A,q*x*w₁∈W)(h2l:∀x∈QZ A,q*x*w₂∈W)
  (h1r:∀x∈QZ A,w₁*x*p∈W)(h2r:∀x∈QZ A,w₂*x*p∈W)
  (hind:∀c₁ c₂:K,c₁•w₁+c₂•w₂∈W→ c₁=0∧c₂=0):False:=by
 obtain⟨n,X,hX⟩:=hrep;have hB:∀i,∃B:ℕ,Q1 A (X i)→ ∀(r:ℕ) (x:Fin r→ X i),(∀c:Fin r→ K,∑ k,algebraMap K A (c k)•x k=0→ c=0)→ r≤ B:=by
  intro i;by_cases hf:Q1 A (X i)
  ·obtain⟨B,hB⟩:=V7 (K:=K) (A:=A) (X i);exact⟨B,fun _=>hB⟩
  ·exact⟨0,fun h=>absurd h hf⟩
 choose B hB using hB;obtain⟨r,hr⟩:∃r,r=(∑ i,B i)+1:=⟨_,rfl⟩;obtain⟨N,hN⟩:∃N,N=K3 q p W w₁ w₂ r:=⟨_,rfl⟩;have hsum:∀v:Fin r→ A,v=∑ k,v k•(Pi.single k (1:A):Fin r→ A):=by
  intro v
  funext l
  simp[Finset.sum_apply,Pi.single_apply]
 have hz:∀v:Fin r→ A,(∀k,v k*p=0)→ v∈N:=fun v hv=>hN▸WH hv;have hlin:∀c:Fin r→ K,∑ k,algebraMap K A (c k)•N.mkQ (Pi.single k (1:A))=0→ c=0:=by
  intro c hc;refine W9 (q:=q) (p:=p) (W:=W) (w₂:=w₂) h1p h1q hind ?_;rw[←hN,hsum fun k=>algebraMap K A (c k),←QP,←Submodule.mkQ_apply,map_sum];simpa only[map_smul]using hc
 have hker:∀v:Fin r→ A,N.mkQ v=0↔v∈N:=fun v=>by rw[Submodule.mkQ_apply,QP]
 have hindec:IsIndecomposable A ((Fin r→ A) ⧸ N):=by
  constructor
  ·by_contra hnt;rw[not_nontrivial_iff_subsingleton]at hnt
   have:=congrFun (hlin (fun _=>1) (Subsingleton.elim _ _)) ⟨0,by omega⟩
   exact one_ne_zero this
  ·intro N₁ N₂ hc;have hdec:∀k:Fin r,∃a:Fin r→ A,N.mkQ a∈N₁ ∧N.mkQ (Pi.single k (1:A) - a)∈N₂:=by
    intro k
    have:N.mkQ (Pi.single k (1:A))∈N₁⊔N₂:=by
     rw[hc.sup_eq_top];exact QR
    obtain⟨y,hy,z,hz,hyz⟩:=Submodule.mem_sup.1 this;obtain⟨a,rfl⟩:=N.mkQ_surjective y;refine⟨a,hy,?_⟩;rw[map_sub,←hyz,add_sub_cancel_left];exact hz
   choose a ha1 ha2 using hdec;have ha:∀v∈N,∑ k,v k•a k∈N:=by
    intro v hv;have m1:N.mkQ (∑ k,v k•a k)∈N₁:=by
     rw[map_sum];exact N₁.sum_mem fun k _=>by
      rw[map_smul];exact N₁.smul_mem _ (ha1 k)
    have m2:N.mkQ (∑ k,v k•(Pi.single k (1:A) - a k))∈N₂:=by
     rw[map_sum];exact N₂.sum_mem fun k _=>by
      rw[map_smul];exact N₂.smul_mem _ (ha2 k)
    have m3:N.mkQ (∑ k,v k•(Pi.single k (1:A) - a k)) =
      - N.mkQ (∑ k,v k•a k):=by
     simp only[smul_sub,Finset.sum_sub_distrib];rw[←hsum v,map_sub,(hker v).2 hv,zero_sub]
    rw[m3]at m2;exact(hker _).1 (Submodule.disjoint_def.1 hc.disjoint _ m1 (N₂.neg_mem_iff.1 m2))
   have ha':=ha;rw[hN]at ha';obtain⟨c,hcc⟩:=WJ hp hq hsp hsq h1p h2p h1q h2q h1l h2l h1r h2r hind ha';by_cases hc0:c=0
   ·left
    have:=TT (K:=K) (M:=N₂.comap N.mkQ) hp hz (N.le_comap_mkQ N₂)
     (a:=fun k=>Pi.single k (1:A) - a k) ha2 (c:=1) one_ne_zero (by
      intro k l;have h1:=(QZ A).neg_mem (hcc k l);convert h1 using 1;rw[hc0];by_cases hkl:k=l
      ·subst hkl;simp only[Pi.sub_apply,Pi.single_eq_same,if_true,mul_sub,sub_mul,mul_one,hp,one_smul,zero_smul];abel
      ·rw[Pi.sub_apply,Pi.single_eq_of_ne (Ne.symm hkl),if_neg hkl,if_neg hkl];simp)
    rw[Submodule.eq_bot_iff];intro x hx;obtain⟨v,rfl⟩:=N.mkQ_surjective x;have hv:v∈N₂.comap N.mkQ:=this▸QR;exact Submodule.disjoint_def.1 hc.disjoint _ hx hv
   ·right
    have:=TT (K:=K) (M:=N₁.comap N.mkQ) hp hz (N.le_comap_mkQ N₁) ha1 hc0 hcc
    rw[Submodule.eq_bot_iff];intro x hx;obtain⟨v,rfl⟩:=N.mkQ_surjective x;have hv:v∈N₁.comap N.mkQ:=this▸QR;exact Submodule.disjoint_def.1 hc.disjoint _ hv hx
 obtain⟨i,⟨e⟩⟩:=hX (ModuleCat.of A ((Fin r→ A) ⧸ N))
  (inferInstanceAs (Q1 A ((Fin r→ A) ⧸ N))) hindec
 have hfin:Q1 A (X i) :=haveI:Q1 A (ModuleCat.of A ((Fin r→ A) ⧸ N)) :=inferInstanceAs (Q1 A ((Fin r→ A) ⧸ N))
  Module.Finite.equiv e
 have h1:=hB i hfin r (fun k=>e (N.mkQ (Pi.single k (1:A)))) (fun c hc=>hlin c (by
  apply e.injective;rw[map_zero,map_sum];simpa only[map_smul]using hc))
 have h2:=Finset.single_le_sum (f:=B) (fun _ _=>Nat.zero_le _) (QV i);omega
theorem KJ (K:Type){A:Type} [Field K][Ring A][Algebra K A][FiniteDimensional K A] :
  ∃n,∀x∈QZ A ^ n,x=0:=by
 have:IsArtinianRing A:=IsArtinianRing.of_finite K A
 obtain⟨n,hn⟩:=IsSemiprimaryRing.isNilpotent (R:=A);refine⟨n,fun x hx=>?_⟩;rw[hn]at hx;exact hx
def YN (K:Type){A:Type} [Field K][Ring A][Algebra K A](p:A):Submodule K A where
 carrier:={x|x∈QZ A∧p*x=x∧x*p=x}
 zero_mem':=⟨zero_mem _,mul_zero _,zero_mul _⟩
 add_mem':=by
  rintro x y ⟨h1,h2,h3⟩ ⟨h1',h2',h3'⟩;exact⟨add_mem h1 h1',by rw[mul_add,h2,h2'],by rw[add_mul,h3,h3']⟩
 smul_mem':=by
  rintro c x ⟨h1,h2,h3⟩;refine⟨?_,by rw[QG,h2],by rw[QF,h3]⟩
  rw[Algebra.smul_def];exact Ideal.mul_mem_left _ _ h1
theorem P0 {K A:Type} [Field K][Ring A][Algebra K A][FiniteDimensional K A]
  (hrep:RepFinite A){p:A}(hp:p*p=p)(hp0:p≠0)
  (hsp:∀x,∃c:K,p*x*p - c•p∈QZ A) :
  ∃t:A,t∈QZ A∧p*t=t∧t*p=t ∧(∀x,p*x*p*t=t*(p*x*p)) ∧(∀x,∃(c:K)(y:A),p*x*p=c•p+p*y*p*t):=by
 have hppl:∀x:A,p*(p*x)=p*x:=fun x=>by rw[←QA,hp]
 have hmem:∀x∈QZ A,p*x*p∈YN K p:=fun x hx =>
  ⟨Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hx),by rw[QA,hppl],by rw[QA,hp]⟩
 have hlm:∀x:A,∀y∈YN K p,p*x*y∈YN K p:=fun x y hy =>
  ⟨Ideal.mul_mem_left _ _ hy.1,by rw[QA,hppl],by rw[QA,hy.2.2]⟩
 have hle:YN K p*YN K p≤ YN K p:=by
  rw[Submodule.mul_le];intro x hx y hy
  have:=hlm x y hy
  rwa [hx.2.1]at this
 have hl:∀x∈QZ A,∀y∈YN K p,p*x*y∈YN K p*YN K p:=by
  intro x hx y hy
  have:=QD (hmem x hx) hy
  rwa [QA (p*x) p y,hy.2.1]at this
 have hr:∀x∈QZ A,∀y∈YN K p,y*x*p∈YN K p*YN K p:=by
  intro x hx y hy
  have:=QD hy (hmem x hx)
  rwa [←QA,←QA,hy.2.2]at this
 obtain⟨t,ht,hgen⟩:∃t∈YN K p,∀x∈YN K p,∃c:K,x - c•t∈YN K p*YN K p:=by
  by_cases h:∀x∈YN K p,x∈YN K p*YN K p
  ·exact⟨0,zero_mem _,fun x hx=>⟨0,by simpa using h x hx⟩⟩
  ·push Not at h;obtain⟨t,ht,htn⟩:=h;refine⟨t,ht,fun x hx=>?_⟩;by_contra hcon;push Not at hcon;refine kronecker hrep hp hp hp0 hsp hsp (YN K p*YN K p) (fun w hw=>(hle hw).1)
    (fun w hw=>(hle hw).2.2) (fun w hw=>(hle hw).2.1) (fun x w hw=>?_)
    (w₁:=t) (w₂:=x) ht.1 hx.1 ht.2.2 hx.2.2 ht.2.1 hx.2.1
    (fun y hy=>hl y hy t ht) (fun y hy=>hl y hy x hx)
    (fun y hy=>hr y hy t ht) (fun y hy=>hr y hy x hx) ?_
   ·refine Submodule.mul_induction_on hw (fun m hm n hn=>?_) (fun m n hm hn=>?_)
    ·rw[←QA];exact QD (hlm x m hm) hn
    ·rw[mul_add];exact add_mem hm hn
   ·intro c₁ c₂ hc;have h2:c₂=0:=by
     by_contra h2;apply hcon (-(c₂⁻¹*c₁))
     have:=(YN K p*YN K p).smul_mem c₂⁻¹ hc
     convert this using 1;rw[smul_add,smul_smul,smul_smul,inv_mul_cancel₀ h2,one_smul,neg_smul,sub_neg_eq_add,add_comm]
    refine⟨by_contra fun h1=>htn ?_,h2⟩
    have:=(YN K p*YN K p).smul_mem c₁⁻¹ hc
    rwa [h2,zero_smul,add_zero,smul_smul,inv_mul_cancel₀ h1,one_smul]at this
 obtain⟨U,hU⟩:∃U,U=Subalgebra.toSubmodule (Algebra.adjoin K {t})⊓YN K p:=⟨_,rfl⟩;have htU:t∈U:=by
  rw[hU];exact⟨Algebra.subset_adjoin rfl,ht⟩
 have hUJ:U≤ YN K p:=hU▸inf_le_right;have hUU:U*U≤ U:=by
  rw[Submodule.mul_le];intro x hx y hy;have h1:=hle (QD (hUJ hx) (hUJ hy));rw[hU]at hx hy ⊢;exact⟨mul_mem (S:=Subalgebra K A) hx.1 hy.1,h1⟩
 have claim:∀n:ℕ,YN K p≤ U⊔YN K p ^ (n+1):=by
  intro n
  induction n with
  | zero =>
   rw[zero_add,pow_one];exact le_sup_right
  | succ n ih =>
   have h1:YN K p*YN K p≤ U⊔YN K p ^ (n+1+1):=by
    have s1:YN K p*YN K p ^ (n+1)≤ U⊔YN K p ^ (n+1+1):=by
     rw[←pow_succ'];exact le_sup_right
    have s2:YN K p*U≤ U⊔YN K p ^ (n+1+1):=by
     refine(mul_le_mul' ih le_rfl).trans ?_;rw[Submodule.sup_mul];refine sup_le (hUU.trans le_sup_left) ?_;refine(mul_le_mul' le_rfl hUJ).trans ?_;rw[←pow_succ];exact le_sup_right
    refine(mul_le_mul' le_rfl ih).trans ?_;rw[Submodule.mul_sup];exact sup_le s2 s1
   intro x hx;obtain⟨c,hc⟩:=hgen x hx
   have:=add_mem (QH (U.smul_mem c htU)) (h1 hc)
   rwa [add_sub_cancel]at this
 have hpow:∀n:ℕ,∀x∈YN K p ^ (n+1),x∈QZ A ^ (n+1):=by
  intro n
  induction n with
  | zero =>
   intro x hx;rw[zero_add,pow_one]at hx;rw[zero_add,Submodule.pow_one];exact hx.1
  | succ n ih =>
   intro x hx;rw[pow_succ]at hx;rw[Submodule.pow_succ];exact Submodule.mul_induction_on hx (fun m hm n hn=>QS (ih m hm) hn.1)
    (fun m n hm hn=>add_mem hm hn)
 obtain⟨n,hn⟩:=KJ K (A:=A);have hadj:∀x∈YN K p,∃P:Polynomial K,x=Polynomial.aeval t P:=by
  intro x hx;obtain⟨u,hu,v,hv,rfl⟩:=Submodule.mem_sup.1 (claim n hx);have hv0:v=0:=by
   have:=hpow n v hv
   rw[Submodule.pow_succ]at this;exact hn v (Ideal.mul_le_left this)
  rw[hU]at hu;have h1:u∈Algebra.adjoin K {t}:=hu.1;rw[Algebra.adjoin_singleton_eq_range_aeval]at h1;obtain⟨P,hP⟩:=h1;exact⟨P,by rw[hv0,add_zero,←hP];rfl⟩
 have hdec:∀x:A,∃(c:K) (P:Polynomial K),p*x*p=c•p+Polynomial.aeval t P ∧Polynomial.aeval t P∈YN K p:=by
  intro x;obtain⟨c,hc⟩:=hsp x;have h1:p*x*p - c•p∈YN K p:=by
   refine⟨hc,?_,?_⟩
   ·rw[mul_sub,QG,hp,QA,hppl]
   ·rw[sub_mul,QF,hp,QA,hp]
  obtain⟨P,hP⟩:=hadj _ h1;exact⟨c,P,by rw[←hP,add_sub_cancel],hP▸h1⟩
 refine⟨t,ht.1,ht.2.1,ht.2.2,fun x=>?_,fun x=>?_⟩
 ·obtain⟨c,P,hP,-⟩:=hdec x;have hcom:Polynomial.aeval t P*t=t*Polynomial.aeval t P:=by
   have h1:Polynomial.aeval t (P*Polynomial.X)=Polynomial.aeval t (Polynomial.X*P):=by rw[mul_comm]
   simpa only[map_mul,Polynomial.aeval_X]using h1
  rw[hP,add_mul,mul_add,QF,QG,ht.2.1,ht.2.2,hcom]
 ·obtain⟨c,P,hP,hPm⟩:=hdec x;refine⟨c+P.coeff 0,Polynomial.aeval t P.divX,?_⟩;have h1:Polynomial.aeval t P =
    Polynomial.aeval t P.divX*t+algebraMap K A (P.coeff 0):=by
   conv_lhs=>rw[←Polynomial.divX_mul_X_add P]
   rw[map_add,map_mul,Polynomial.aeval_X,Polynomial.aeval_C]
  have h2:=hPm.2.1;rw[hP,←h2,h1,mul_add,←Algebra.commutes,←Algebra.smul_def,mul_assoc (p*Polynomial.aeval t P.divX) p t,ht.2.1,QA,add_smul];abel
theorem L0 {K A:Type} [Field K][Ring A][Algebra K A][FiniteDimensional K A]{p q:A}
  (X Y:Submodule K A)
  (hXl:∀x,∀w∈X,q*x*w∈X)(hXr:∀x,∀w∈X,w*x*p∈X)(h:¬X≤ Y) :
  ∃w∈X,w∉Y∧(∀x∈QZ A,q*x*w∈Y) ∧∀x∈QZ A,w*x*p∈Y:=by
 classical
 obtain⟨n,hn⟩:=KJ K (A:=A);have hex:∃m,∀w∈X,w∈QZ A ^ m→ w∈Y :=⟨n,fun w _ hw=>by rw[hn w hw];exact zero_mem _⟩
 obtain⟨m,hm,hmin⟩:∃m,(∀w∈X,w∈QZ A ^ m→ w∈Y) ∧∀k < m,¬∀w∈X,w∈QZ A ^ k→ w∈Y :=⟨Nat.find hex,Nat.find_spec hex,fun k hk=>Nat.find_min hex hk⟩
 cases m with
 | zero =>
  exact absurd (fun w hw=>hm w hw (by
   rw[Submodule.pow_zero,Ideal.one_eq_top];exact QR)) h
 | succ m =>
  have h1:=hmin m (Nat.lt_succ_self m);push Not at h1;obtain⟨w,hwX,hwJ,hwY⟩:=h1;refine⟨w,hwX,hwY,fun x hx=>hm _ (hXl x w hwX) ?_,fun x hx=>hm _ (hXr x w hwX) ?_⟩
  ·rw[Ideal.IsTwoSided.pow_succ];exact QS (Ideal.mul_mem_left _ _ hx) hwJ
  ·rw[Submodule.pow_succ,QA];exact QS hwJ (Ideal.mul_mem_right _ _ hx)
theorem chain {K A:Type} [Field K][Ring A][Algebra K A][FiniteDimensional K A]
  (hrep:RepFinite A){p q:A}(hp:p*p=p)(hq:q*q=q)(hp0:p≠0)
  (hsp:∀x,∃c:K,p*x*p - c•p∈QZ A)
  (hsq:∀x,∃c:K,q*x*q - c•q∈QZ A)
  (hqp:∀x,q*x*p∈QZ A)
  (X Y:Submodule K A)(hX:∀w∈X,q*w*p=w)(hY:∀w∈Y,q*w*p=w)
  (hXl:∀x,∀w∈X,q*x*w∈X)(hYl:∀x,∀w∈Y,q*x*w∈Y)
  (hXr:∀x,∀w∈X,w*x*p∈X)(hYr:∀x,∀w∈Y,w*x*p∈Y) :
  X≤ Y∨Y≤ X:=by
 by_contra hcon;rw[not_or]at hcon;obtain⟨w₁,h1,h1n,h1l,h1r⟩:=L0 X Y hXl hXr hcon.1;obtain⟨w₂,h2,h2n,h2l,h2r⟩:=L0 Y X hYl hYr hcon.2;have hJ:∀w,q*w*p=w→ w∈QZ A:=fun w hw=>hw▸hqp w;have hR:∀w,q*w*p=w→ w*p=w:=fun w hw=>by rw[←hw,QA,hp]
 have hL:∀w,q*w*p=w→ q*w=w:=fun w hw=>by rw[←hw,←QA,←QA,hq]
 refine kronecker hrep hp hq hp0 hsp hsq (X⊓Y) (fun w hw=>hJ w (hX w hw.1))
  (fun w hw=>hR w (hX w hw.1)) (fun w hw=>hL w (hX w hw.1))
  (fun x w hw=>⟨hXl x w hw.1,hYl x w hw.2⟩) (hJ _ (hX _ h1)) (hJ _ (hY _ h2))
  (hR _ (hX _ h1)) (hR _ (hY _ h2)) (hL _ (hX _ h1)) (hL _ (hY _ h2))
  (fun x hx=>⟨hXl x _ h1,h1l x hx⟩) (fun x hx=>⟨h2l x hx,hYl x _ h2⟩)
  (fun x hx=>⟨hXr x _ h1,h1r x hx⟩) (fun x hx=>⟨h2r x hx,hYr x _ h2⟩) ?_
 intro c₁ c₂ hc;constructor
 ·by_contra h;apply h1n
  have:=(Submodule.add_mem_iff_left Y (Y.smul_mem c₂ h2)).1 hc.2
  exact(Submodule.smul_mem_iff Y h).1 this
 ·by_contra h;apply h2n
  have:=(Submodule.add_mem_iff_right X (X.smul_mem c₁ h1)).1 hc.1
  exact(Submodule.smul_mem_iff X h).1 this
theorem VD {K N:Type} [Field K][AddCommGroup N][Module K N]
  (E h a b:Module.End K N)(hh:h*E+E*h=1)(ha:a*E=E*a)(hb:b*E=E*b) :
  LinearMap.trace K N (h*(a*b))=LinearMap.trace K N (h*(b*a)):=by
 have hc:E*(h*a - a*h)=-((h*a - a*h)*E):=by
  have h1:E*(h*a - a*h)+(h*a - a*h)*E=0:=by
   calc E*(h*a - a*h)+(h*a - a*h)*E
     = E*h*a - (E*a)*h+h*(a*E) - a*(h*E):=by noncomm_ring
    _=E*h*a - (a*E)*h+h*(E*a) - a*(h*E):=by rw[ha]
    _=(h*E+E*h)*a - a*(h*E+E*h):=by noncomm_ring
    _=0:=by rw[hh];simp
  exact eq_neg_of_add_eq_zero_left h1
 have h2:LinearMap.trace K N ((h*a - a*h)*b)=0:=by
  have e1:(h*a - a*h)*b=h*E*((h*a - a*h)*b)+E*(h*((h*a - a*h)*b)):=by
   calc (h*a - a*h)*b=1*((h*a - a*h)*b):=by rw[one_mul]
    _=_:=by rw[←hh];noncomm_ring
  rw[e1,map_add,LinearMap.trace_mul_comm K E,←map_add];have e2:h*E*((h*a - a*h)*b)+h*((h*a - a*h)*b)*E=0:=by
   calc h*E*((h*a - a*h)*b)+h*((h*a - a*h)*b)*E
     = h*(E*(h*a - a*h))*b+h*(h*a - a*h)*(b*E):=by noncomm_ring
    _=0:=by rw[hc,hb];noncomm_ring
  rw[e2,map_zero]
 have e3:h*(a*b)=(h*a - a*h)*b+a*(h*b):=by noncomm_ring
 rw[e3,map_add,h2,zero_add,LinearMap.trace_mul_comm,QA]
theorem VN {K N:Type} [Field K][AddCommGroup N][Module K N]
  (E:Module.End K N)(h0:E*E=0)(hex:∀v,E v=0→ ∃w,v=E w) :
  ∃h:Module.End K N,h*E+E*h=1:=by
 obtain⟨g,hg⟩:=E.rangeRestrict.exists_rightInverse_of_surjective E.range_rangeRestrict;obtain⟨g',hg'⟩:=LinearMap.exists_extend g;have key:∀w,E (g' (E w))=E w:=by
  intro w;have h1:g' (E w)=g ⟨E w,w,rfl⟩:=by rw[←hg'];rfl
  rw[h1];have h2:=LinearMap.congr_fun hg ⟨E w,w,rfl⟩;exact congrArg Subtype.val h2
 have h00:∀w,E (E w)=0:=fun w=>LinearMap.congr_fun h0 w;refine⟨g'*(1 - g'*E),?_⟩;ext v;have h1:E (v - g' (E v))=0:=by rw[map_sub,key,sub_self]
 obtain⟨w,hw⟩:=hex _ h1;simp only[LinearMap.add_apply,Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply];rw[h00,map_zero,sub_zero,hw,key,←hw];abel
theorem VI {K N:Type} [Field K][AddCommGroup N][Module K N][Q1 K N]
  (E h P:Module.End K N)(h0:∀v,E (E v)=0)(hh:h*E+E*h=1)
  (hP:∀v,P (E v)=E (P v))(u:N)(hu:P u=u)(hEu:E u≠0)
  (hr:∀v,∃c:K,E (P v)=c•E u):LinearMap.trace K N (h*(E*P))=1:=by
 obtain⟨g,hg⟩:=Module.Projective.exists_dual_ne_zero K hEu;have hh':∀v,h (E v)+E (h v)=v:=fun v=>LinearMap.congr_fun hh v;have h1:h*(E*P)=(((g (E u))⁻¹•g).comp (E*P)).smulRight (h (E u)):=by
  ext v;obtain⟨c,hc⟩:=hr v;simp only[Module.End.mul_apply,LinearMap.smulRight_apply,QN,LinearMap.smul_apply,hc,map_smul,smul_eq_mul];congr 1
  field_simp
 rw[h1,LinearMap.trace_smulRight];have h2:E (h (E u))=E u:=by
  have:=hh' (E u)
  rwa [h0,map_zero,zero_add]at this
 simp only[Module.End.mul_apply,QN,LinearMap.smul_apply,smul_eq_mul];rw[←hP,h2,hP,hu];exact inv_mul_cancel₀ hg
theorem PC {A:Type} [Ring A]{z t s:A}(hz:z*t=t*z)(ht:IsNilpotent t)
  (h:s=z*t*s):s=0:=by
 have h1:IsNilpotent (z*t):=Commute.isNilpotent_mul_left hz ht;have h2:(1 - z*t)*s=0:=by rw[sub_mul,one_mul,←h,sub_self]
 exact(h1.isUnit_one_sub.mul_right_eq_zero).1 h2
theorem U5 {K A:Type} [Field K][Ring A][Algebra K A][FiniteDimensional K A]
    {p t:A}(hp:p*p=p)(hpt:p*t=t)(htp:t*p=t)(hnil:IsNilpotent t)
    (hcomm:∀x,p*x*p*t=t*(p*x*p))
    (hgen:∀x,∃(c:K)(y:A),p*x*p=c•p+p*y*p*t)
    (k:ℕ)(hk:t ^ (k+1)≠0)
    (hfree:∀a,a*p*t ^ k*t=0→ ∃b,a*p*t ^ k=b*p*t ^ (k+1)) :
    ∃φ:A →ₗ[K] K,(∀a b,φ (a*b)=φ (b*a))∧φ t≠0:=by
  obtain⟨q,hq⟩:∃q,q=p*t ^ k:=⟨_,rfl⟩;obtain⟨T,hT⟩:∃T,T=t ^ (k+1):=⟨_,rfl⟩;have htq:t*q=T:=by rw[hq,hT,←QA,htp,pow_succ']
  have hqt:q*t=T:=by rw[hq,hT,pow_succ',QA,←pow_succ,pow_succ',←QA,hpt]
  have hTt:T*t=t*T:=by rw[hT,←pow_succ,←pow_succ']
  have hpT:p*T=T:=by rw[hT,pow_succ',←QA,hpt]
  have hfree':∀a,a*T=0→ ∃b,a*q=b*T:=by
    intro a ha;obtain⟨b,hb⟩:=hfree a (by
      rw[←hqt,hq]at ha;simpa only[QA]using ha)
    refine⟨b,?_⟩;rw[hq,←QA,hb,QA,←hT,hpT]
  obtain⟨I,hI⟩:∃I:Submodule A A,∀a,a∈I↔∃b,a*q=b*(t*T) :=
    ⟨{ carrier:={a|∃b,a*q=b*(t*T)}
       add_mem':=by
         rintro a a' ⟨b,hb⟩ ⟨b',hb'⟩;exact⟨b+b',by rw[add_mul,add_mul,hb,hb']⟩
       zero_mem':=⟨0,by rw[zero_mul,zero_mul]⟩
       smul_mem':=by
         rintro c a ⟨b,hb⟩;exact⟨c*b,by rw[smul_eq_mul,QA,hb,QA]⟩ },fun a=>Iff.rfl⟩
  have hI0:∀a,a*q=0→ a∈I:=fun a ha=>(hI a).2 ⟨0,by rw[ha,zero_mul]⟩
  have hle:I≤ I.comap (LinearMap.toSpanSingleton A A t):=by
    intro a ha;obtain⟨b,hb⟩:=(hI a).1 ha;refine(hI _).2 ⟨b*t,?_⟩
    calc a*t*q=a*q*t:=by rw[QA,htq,←hqt,QA]
      _=b*t*(t*T):=by rw[hb,QA,QA,hTt,←QA]
  obtain⟨E0,hE0⟩:∃E0:(A ⧸ I) →ₗ[A] (A ⧸ I),∀a:A,E0 (Submodule.Quotient.mk a)=Submodule.Quotient.mk (a*t) :=⟨I.mapQ I (LinearMap.toSpanSingleton A A t) hle,fun a=>rfl⟩;obtain⟨E,hE⟩:∃E:Module.End K (A ⧸ I),∀v,E v=E0 v :=⟨E0.restrictScalars K,fun v=>rfl⟩;have hmk:∀a b:A,a - b∈I → (Submodule.Quotient.mk a:A ⧸ I)=Submodule.Quotient.mk b :=fun a b h=>(Submodule.Quotient.eq I).2 h;have hEE:∀v,E (E v)=0:=by
    intro v;obtain⟨a,rfl⟩:=Submodule.Quotient.mk_surjective I v;rw[hE,hE,hE0,hE0,QP,hI];exact⟨a,by rw[QA,htq,QA]⟩
  have hex:∀v,E v=0→ ∃w,v=E w:=by
    intro v hv;obtain⟨a,rfl⟩:=Submodule.Quotient.mk_surjective I v;rw[hE,hE0,QP,hI]at hv;obtain⟨b,hb⟩:=hv;rw[QA,htq]at hb;obtain⟨c,hc⟩:=hfree' (a - b*t) (by rw[sub_mul,hb,QA,sub_self])
    refine⟨Submodule.Quotient.mk (b+c),?_⟩;rw[hE,hE0];apply hmk;apply hI0;have h1:(a - (b+c)*t)*q=(a - b*t)*q - c*(t*q):=by noncomm_ring
    rw[h1,hc,htq,sub_self]
  obtain⟨h,hh⟩:=VN E (LinearMap.ext hEE) hex;have hLE:∀a:A,Algebra.lsmul K K (A ⧸ I) a*E=E*Algebra.lsmul K K (A ⧸ I) a:=by
    intro a;ext v;simp only[Module.End.mul_apply,Algebra.lsmul_coe,hE,map_smul]
  have hLt:Algebra.lsmul K K (A ⧸ I) t=E*Algebra.lsmul K K (A ⧸ I) p:=by
    refine LinearMap.ext fun v=>?_;obtain⟨a,rfl⟩:=Submodule.Quotient.mk_surjective I v;simp only[Module.End.mul_apply,Algebra.lsmul_coe,hE,←Submodule.Quotient.mk_smul,smul_eq_mul,hE0];apply hmk;apply hI0;have h1:t*a*q=p*a*T:=by
      calc t*a*q=t*p*a*(p*p*t ^ k):=by rw[htp,hp,hq]
        _=t*(p*a*p)*(p*t ^ k):=by simp only[QA]
        _=p*a*(p*(t*q)):=by rw[←hcomm,hq];simp only[QA]
        _=p*a*T:=by rw[htq,hpT]
    rw[sub_mul,h1,QA (p*a),htq,sub_self]
  refine⟨(LinearMap.trace K (A ⧸ I)).comp ((Q6 K h).comp
    (Algebra.lsmul K K (A ⧸ I)).toLinearMap),?_,?_⟩
  · intro a b
    simp only[QN,AlgHom.toLinearMap_apply,LinearMap.mulLeft_apply,map_mul];exact VD E h _ _ hh (hLE a) (hLE b)
  · simp only[QN,AlgHom.toLinearMap_apply,LinearMap.mulLeft_apply]
    rw[hLt,VI E h _ hEE hh (fun v=>LinearMap.congr_fun (hLE p) v)
      (Submodule.Quotient.mk p) ?_ ?_ ?_]
    · exact one_ne_zero
    · simp only[Algebra.lsmul_coe,←Submodule.Quotient.mk_smul,smul_eq_mul,hp]
    · rw[hE,hE0,hpt,Ne,QP,hI]
      rintro⟨b,hb⟩;apply hk;rw[←hT];refine PC (hcomm b) hnil ?_
      calc T=p*T:=hpT.symm
        _=p*(b*(t*T)):=by rw[←hb,htq]
        _=p*(b*(p*t*T)):=by rw[hpt]
        _=p*b*p*t*T:=by simp only[QA]
    · intro v
      obtain⟨a,rfl⟩:=Submodule.Quotient.mk_surjective I v;obtain⟨c,y,hy⟩:=hgen a;refine⟨c,?_⟩;simp only[Algebra.lsmul_coe];rw[←Submodule.Quotient.mk_smul,smul_eq_mul,hE,hE0,hE,hE0,←Submodule.Quotient.mk_smul];apply hmk;refine(hI _).2 ⟨p*y*p,?_⟩;have h1:p*a*t=c•(p*t)+p*y*p*t*t:=by
        calc p*a*t=p*a*p*t:=by rw[QA (p*a),hpt]
          _=_:=by rw[hy,add_mul,QF]
      rw[h1,add_sub_cancel_left,QA _ t q,htq,QA _ t T]
theorem TU {K A:Type} [Field K][Ring A][Algebra K A][FiniteDimensional K A]
  {a:A}(ha:a∈QZ A):IsNilpotent a:=by
 have:IsArtinianRing A:=IsArtinianRing.of_finite K A
 obtain⟨m,hm⟩:=IsSemiprimaryRing.isNilpotent (R:=A);refine⟨m,?_⟩;have h:=Ideal.pow_mem_pow ha m;rw[hm]at h;exact h
theorem TV {K A:Type} [Field K][Ring A][Algebra K A][FiniteDimensional K A]
  {p t:A}(hp:p*p=p)(hp0:p≠0)(htJ:t∈QZ A)
  (hgen:∀x,∃(c:K)(y:A),p*x*p=c•p+p*y*p*t) :
  ∀x∈QZ A,∃y,p*x*p=p*y*p*t:=by
 intro x hx;obtain⟨c,y,hy⟩:=hgen x;by_cases hc:c=0
 ·exact⟨y,by rw[hy,hc,zero_smul,zero_add]⟩
 exfalso;have h1:c•p∈QZ A:=by
  have h2:c•p=p*x*p - p*y*p*t:=by rw[hy,add_sub_cancel_right]
  rw[h2];exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hx))
   (Ideal.mul_mem_left _ _ htJ)
 have h2:p∈QZ A:=by
  have h3:p=algebraMap K A c⁻¹*(c•p):=by rw[←Algebra.smul_def,smul_smul,inv_mul_cancel₀ hc,one_smul]
  rw[h3];exact Ideal.mul_mem_left _ _ h1
 exact hp0 (PC (z:=1) (t:=p) (by rw[one_mul,mul_one]) (TU (K:=K) h2)
  (by rw[one_mul,hp]))
theorem VR {K A:Type} [Field K][Ring A][Algebra K A][FiniteDimensional K A]
    (hrep:RepFinite A){d:ℕ}(hd:GlDimLE A d){n:ℕ}(e:Fin n→ A)
    (hid:∀i,IsIdempotentElem (e i)∧e i≠0)(horth:∀i j,i≠j→ e i*e j=0)
    (hsum:∑ i,e i=1)
    (hs:∀i (x:A),∃c:K,e i*x*e i - c•e i∈QZ A)
    (ho:∀i j,i≠j→ ∀x:A,e j*x*e i∈QZ A)(i:Fin n) :
    ∃t:A,t∈QZ A∧e i*t=t∧t*e i=t ∧(∀x,e i*x*e i*t=t*(e i*x*e i)) ∧(∀x,∃(c:K)(y:A),e i*x*e i=c•e i+e i*y*e i*t) ∧t ^ (2*n+1)=0:=by
  obtain⟨t,htJ,hpt,htp,hcomm,hgen⟩:=P0 hrep (hid i).1 (hid i).2 (hs i);refine⟨t,htJ,hpt,htp,hcomm,hgen,?_⟩;by_contra hne;have hnil:IsNilpotent t:=TU (K:=K) htJ;have hpow:∀k,k≤ 2*n→ t ^ (k+1)≠0 :=fun k hk h=>hne (pow_eq_zero_of_le (by omega) h)
  have hpT:∀k,e i*t ^ (k+1)=t ^ (k+1):=fun k=>by rw[pow_succ',←QA,hpt]
  have hTp:∀k,t ^ (k+1)*e i=t ^ (k+1):=fun k=>by rw[pow_succ,QA,htp]
  have hdiag:∀k,k≤ 2*n→ ∀a,e i*a*e i*t ^ k*t=0 → ∃b,e i*a*e i*t ^ k=b*e i*t ^ (k+1):=by
    intro k hk a ha;obtain⟨c,y,hy⟩:=hgen a;by_cases hc:c=0
    · refine⟨e i*y,?_⟩
      rw[hy,hc,zero_smul,zero_add,pow_succ'];simp only[QA]
    · exfalso
      apply hpow k hk;refine PC (z:=(-c⁻¹)•(e i*y*e i)) (t:=t) ?_ hnil ?_
      · rw[QF,QG,hcomm y]
      · have h1:c•t ^ (k+1)+e i*y*e i*t*t ^ (k+1)=0:=by
          rw[hy]at ha;rw[←ha,add_mul,add_mul,QF,QF,QA (e i) (t ^ k) t,←pow_succ,hpT,QA (e i*y*e i*t) (t ^ k) t,←pow_succ]
        calc t ^ (k+1)=c⁻¹•(c•t ^ (k+1)):=by
              rw[smul_smul,inv_mul_cancel₀ hc,one_smul]
          _=_:=by rw[eq_neg_of_add_eq_zero_left h1,smul_neg,←neg_smul,QF,QF]
  have hJ:∀k,k≤ 2*n→ ∃j,j≠i∧∃a,e j*a*e i*t ^ k*t=0 ∧∀b,e j*a*e i*t ^ k≠b*e i*t ^ (k+1):=by
    intro k hk;by_contra hcon;have h3:∀j a,e j*a*e i*t ^ k*t=0 → ∃b,e j*a*e i*t ^ k=b*e i*t ^ (k+1):=by
      intro j a h;by_cases hj:j=i
      · rw[hj]at h ⊢
        exact hdiag k hk a h
      · by_contra h'
        exact hcon ⟨j,hj,a,h,fun b hb=>h' ⟨b,hb⟩⟩
    obtain⟨φ,h1,h2⟩:=U5 (hid i).1 hpt htp hnil hcomm hgen k (hpow k hk) (by
      intro a ha;have h4:∀j,∃b,e j*a*e i*t ^ k=b*e i*t ^ (k+1):=fun j=>h3 j a (by
        calc e j*a*e i*t ^ k*t=e j*(a*e i*t ^ k*t):=by simp only[QA]
          _=0:=by rw[ha,mul_zero])
      choose b hb using h4;refine⟨∑ j,b j,?_⟩
      calc a*e i*t ^ k=(∑ j,e j)*(a*e i*t ^ k):=by rw[hsum,one_mul]
        _=∑ j,b j*e i*t ^ (k+1):=by
            rw[Finset.sum_mul];exact QT rfl (fun j _=>by rw[←hb j];simp only[QA])
        _=(∑ j,b j)*e i*t ^ (k+1):=by simp only[Finset.sum_mul])
    exact h2 (PT hd φ h1 htJ)
  have hsep:∀k k' j a a',j≠i→ k+2≤ k'→ e j*a*e i*t ^ k*t=0 → (∀b,e j*a*e i*t ^ k≠b*e i*t ^ (k+1)) → (∀b,e j*a'*e i*t ^ k'≠b*e i*t ^ (k'+1))→ False:=by
    intro k k' j a a' hji hkk h1 h2 h3;have hpi:e i*e i=e i:=(hid i).1;have hpj:e j*e j=e j:=(hid j).1;have hkp:t ^ k*e i=e i*t ^ k:=by
      cases k with
      | zero=>simp
      | succ m=>rw[hpT,hTp]
    have hcommk:∀x,t ^ (k+1)*(e i*x*e i)=e i*x*e i*t ^ (k+1):=fun x =>
      ((show Commute (e i*x*e i) t from hcomm x).pow_right (k+1)).eq.symm
    obtain⟨X,hX⟩:∃X:Submodule K A,∀v,v∈X↔e j*v*e i=v∧v*t=0 :=
      ⟨{ carrier:={v|e j*v*e i=v∧v*t=0}
         add_mem':=by
           rintro v w ⟨hv,hv'⟩ ⟨hw,hw'⟩;exact⟨by rw[mul_add,add_mul,hv,hw],by rw[add_mul,hv',hw',add_zero]⟩
         zero_mem':=⟨by simp,by simp⟩
         smul_mem':=by
           rintro c v ⟨hv,hv'⟩;exact⟨by rw[QG,QF,hv],by rw[QF,hv',smul_zero]⟩ },fun v=>Iff.rfl⟩
    obtain⟨Y,hY⟩:∃Y:Submodule K A,∀v,v∈Y↔∃b,v=e j*b*e i*t ^ (k+1) :=
      ⟨{ carrier:={v|∃b,v=e j*b*e i*t ^ (k+1)}
         add_mem':=by
           rintro v w ⟨b,hb⟩ ⟨b',hb'⟩;exact⟨b+b',by rw[hb,hb'];simp only[mul_add,add_mul]⟩
         zero_mem':=⟨0,by simp⟩
         smul_mem':=by
           rintro c v ⟨b,hb⟩;exact⟨c•b,by rw[hb];simp only[QG,QF]⟩ },fun v=>Iff.rfl⟩
    have hXp:∀w∈X,w*e i=w:=fun w hw=>by rw[←((hX w).1 hw).1,QA,hpi]
    rcases chain hrep (hid i).1 (hid j).1 (hid i).2 (hs i) (hs j) (ho i j hji.symm) X Y
      (fun w hw=>((hX w).1 hw).1)
      (by
        intro w hw;obtain⟨b,rfl⟩:=(hY w).1 hw;rw[QA (e j),QA _ _ (e i),hTp];simp only[←QA,hpj])
      (by
        intro x w hw;refine(hX _).2 ⟨?_,?_⟩
        · rw[QA,QA (e j*x),hXp w hw]
          simp only[←QA,hpj]
        · rw[QA,((hX w).1 hw).2,mul_zero])
      (by
        intro x w hw;obtain⟨b,rfl⟩:=(hY w).1 hw;exact(hY _).2 ⟨x*e j*b,by simp only[QA]⟩)
      (by
        intro x w hw;have hw1:w*x*e i=w*(e i*x*e i):=by
          simp only[←QA];rw[hXp w hw]
        refine(hX _).2 ⟨?_,?_⟩
        · have hw2:e j*w=w:=by
            rw[←((hX w).1 hw).1];simp only[←QA,hpj]
          simp only[←QA,hw2];rw[QA _ (e i) (e i),hpi]
        · rw[hw1,QA,hcomm,←QA,((hX w).1 hw).2,zero_mul])
      (by
        intro x w hw;obtain⟨b,rfl⟩:=(hY w).1 hw;refine(hY _).2 ⟨b*e i*x,?_⟩
        calc e j*b*e i*t ^ (k+1)*x*e i
            = e j*b*e i*(t ^ (k+1)*e i)*x*e i:=by rw[hTp]
          _=e j*b*e i*(t ^ (k+1)*(e i*x*e i)):=by simp only[QA]
          _=e j*b*(e i*e i)*x*e i*t ^ (k+1):=by rw[hcommk];simp only[QA]
          _=_:=by rw[hpi];simp only[QA])with hXY|hYX
    · obtain⟨b,hb⟩:=(hY _).1 (hXY ((hX (e j*a*e i*t ^ k)).2 ⟨by
        rw[QA,QA _ (t ^ k),hkp];simp only[←QA,hpj];rw[QA _ (e i) (e i),hpi],h1⟩))
      exact h2 (e j*b) hb
    · have h4:e j*a'*e i*t ^ (k+1)*t=0 :=((hX _).1 (hYX ((hY _).2 ⟨a',rfl⟩))).2
      obtain⟨m,rfl⟩:=Nat.exists_eq_add_of_le hkk;apply h3 0;rw[zero_mul,zero_mul,pow_add,←QA,pow_succ t (k+1),←QA,h4,zero_mul]
  choose j hji a h1 h2 using hJ;obtain⟨m,m',hmm,heq⟩:=Fintype.exists_ne_map_eq_of_card_lt
    (fun m:Fin (n+1)=>j (2*(m:ℕ)) (by omega)) (by simp)
  have hmm':(m:ℕ)≠m':=fun h=>hmm (Fin.ext h);have hwlog:∀(m m':ℕ) (hm:2*m≤ 2*n) (hm':2*m'≤ 2*n),m < m' → j (2*m) hm=j (2*m') hm'→ False:=by
    intro m m' hm hm' hlt h;refine hsep (2*m) (2*m') _ _ (a (2*m') hm') (hji _ hm) (by omega) (h1 _ hm) (h2 _ hm) ?_
    rw[h];exact h2 _ hm'
  rcases lt_or_gt_of_ne hmm' with h|h
  · exact hwlog _ _ _ _ h heq
  · exact hwlog _ _ _ _ h heq.symm
theorem XB {K A:Type} [Field K][Ring A][Algebra K A]{s t x:A}{m:ℕ}
  (hs:s ^ m=0)(ht:t ^ m=0)(V:A→ Prop)
  (hV:∀v,V v→ ∃(c:K)(v₁ v₂:A),V v₁∧V v₂∧v=c•x+s*v₁+v₂*t) :
  ∀v,V v→ v∈Q4 K
   (Set.range fun r:Fin m × Fin m=>s ^ (r.1:ℕ)*x*t ^ (r.2:ℕ)):=by
 have hz:∀a b,m≤ a∨m≤ b→ ∀v,s ^ a*v*t ^ b=0:=by
  rintro a b (h|h) v
  ·rw[pow_eq_zero_of_le h hs,zero_mul,zero_mul]
  ·rw[pow_eq_zero_of_le h ht,mul_zero]
 have key:∀r a b,2*m≤ a+b+r→ ∀v,V v→ s ^ a*v*t ^ b∈Q4 K
   (Set.range fun r:Fin m × Fin m=>s ^ (r.1:ℕ)*x*t ^ (r.2:ℕ)):=by
  intro r
  induction r with
  | zero =>
   intro a b h v _;rw[hz a b (by omega) v]
   exact Submodule.zero_mem _
  | succ r ih =>
   intro a b h v hv;obtain⟨c,v₁,v₂,hv₁,hv₂,hvv⟩:=hV v hv;have h1:s ^ a*v*t ^ b=c•(s ^ a*x*t ^ b)+s ^ (a+1)*v₁*t ^ b +
     s ^ a*v₂*t ^ (b+1):=by
    rw[hvv,pow_succ s,pow_succ' t];simp only[mul_add,add_mul,QG,QF,QA]
   rw[h1];refine QW _ (QW _ (QJ _ _ ?_)
    (ih (a+1) b (by omega) v₁ hv₁)) (ih a (b+1) (by omega) v₂ hv₂)
   by_cases hab:m≤ a∨m≤ b
   ·rw[hz a b hab];exact Submodule.zero_mem _
   ·exact Submodule.subset_span ⟨(⟨a,by omega⟩,⟨b,by omega⟩),rfl⟩
 intro v hv;have h:=key (2*m) 0 0 (by omega) v hv
 rwa [pow_zero,pow_zero,one_mul,mul_one]at h
theorem X8 {K A:Type} [Field K][Ring A][Algebra K A][FiniteDimensional K A]
    (hrep:RepFinite A){p q s t:A}(hp:p*p=p)(hq:q*q=q)(hp0:p≠0)
    (hq0:q≠0)(hsp:∀x,∃c:K,p*x*p - c•p∈QZ A)
    (hsq:∀x,∃c:K,q*x*q - c•q∈QZ A)
    (hqp:∀x,q*x*p∈QZ A)
    (htJ:t∈QZ A)(htp:t*p=t)
    (hgt:∀x,∃(c:K)(y:A),p*x*p=c•p+p*y*p*t)
    (hsJ:s∈QZ A)(hqs:q*s=s)
    (hcs:∀x,q*x*q*s=s*(q*x*q))
    (hgs:∀x,∃(c:K)(y:A),q*x*q=c•q+q*y*q*s) :
    ∃x,∀v,∃(c:K) (y z:A),q*v*p=c•x+s*(q*y*p)+q*z*p*t:=by
  obtain⟨W,hW⟩:∃W:Submodule K A,∀v,v∈W ↔
      ∃y z,v=s*(q*y*p)+q*z*p*t :=
    ⟨{ carrier:={v|∃y z,v=s*(q*y*p)+q*z*p*t}
       add_mem':=by
         rintro v w ⟨y,z,h⟩ ⟨y',z',h'⟩;exact⟨y+y',z+z',by rw[h,h'];noncomm_ring⟩
       zero_mem':=⟨0,0,by simp⟩
       smul_mem':=by
         rintro c v ⟨y,z,h⟩;exact⟨c•y,c•z,by rw[h];simp only[QG,QF,smul_add]⟩ },fun v=>Iff.rfl⟩
  have hWq:∀w∈W,q*w=w:=by
    intro w hw;obtain⟨y,z,rfl⟩:=(hW w).1 hw;rw[mul_add];simp only[←QA,hqs,hq]
  have hWp:∀w∈W,w*p=w:=by
    intro w hw;obtain⟨y,z,rfl⟩:=(hW w).1 hw;rw[add_mul];simp only[QA,htp,hp]
  have hl:∀v,∀x∈QZ A,q*x*(q*v*p)∈W:=by
    intro v x hx;obtain⟨y,hy⟩:=TV hq hq0 hsJ hgs x hx;refine(hW _).2 ⟨y*q*v,0,?_⟩
    calc q*x*(q*v*p)=q*x*q*(v*p):=by simp only[QA]
      _=s*(q*(y*q*v)*p)+q*0*p*t:=by
          rw[hy,hcs,mul_zero,zero_mul,zero_mul,add_zero];simp only[QA]
  have hr:∀v,∀x∈QZ A,q*v*p*x*p∈W:=by
    intro v x hx;obtain⟨y,hy⟩:=TV hp hp0 htJ hgt x hx;refine(hW _).2 ⟨0,v*p*y,?_⟩
    calc q*v*p*x*p=q*v*(p*x*p):=by simp only[QA]
      _=s*(q*0*p)+q*(v*p*y)*p*t:=by
          rw[hy,mul_zero,zero_mul,mul_zero,zero_add];simp only[QA]
  by_contra hcon;have h1:∃v₁,q*v₁*p∉W:=by
    by_contra h;refine hcon ⟨0,fun v=>?_⟩;have hv:q*v*p∈W:=by
      by_contra h';exact h ⟨v,h'⟩
    obtain⟨y,z,hyz⟩:=(hW _).1 hv;exact⟨0,y,z,by rw[hyz,smul_zero,zero_add]⟩
  obtain⟨v₁,hv₁⟩:=h1;have h2:∃v₂,∀c:K,q*v₂*p - c•(q*v₁*p)∉W:=by
    by_contra h;refine hcon ⟨q*v₁*p,fun v=>?_⟩;have hv:∃c:K,q*v*p - c•(q*v₁*p)∈W:=by
      by_contra h';exact h ⟨v,fun c hc=>h' ⟨c,hc⟩⟩
    obtain⟨c,hc⟩:=hv;obtain⟨y,z,hyz⟩:=(hW _).1 hc;exact⟨c,y,z,by rw[add_assoc,←hyz,add_sub_cancel]⟩
  obtain⟨v₂,hv₂⟩:=h2;refine kronecker hrep hp hq hp0 hsp hsq W ?_ hWp hWq ?_ (hqp v₁) (hqp v₂)
    (by rw[QA,hp]) (by rw[QA,hp]) (by simp only[←QA,hq])
    (by simp only[←QA,hq]) (hl v₁) (hl v₂) (hr v₁) (hr v₂) ?_
  · intro w hw
    have h:=hqp w;rwa [hWq w hw,hWp w hw]at h
  · intro x w hw
    obtain⟨y,z,rfl⟩:=(hW w).1 hw;refine(hW _).2 ⟨x*q*(q*y),x*q*z,?_⟩
    calc q*x*(s*(q*y*p)+q*z*p*t)
        = q*x*(q*s*(q*y*p)+q*z*p*t):=by rw[hqs]
      _=q*x*q*s*(q*y*p)+q*(x*q*z)*p*t:=by simp only[mul_add,QA]
      _=_:=by rw[hcs];simp only[QA]
  · intro c₁ c₂ h
    have hc2:c₂=0:=by
      by_contra hc;apply hv₂ (-(c₂⁻¹*c₁));have h3:q*v₂*p - (-(c₂⁻¹*c₁))•(q*v₁*p) =
          c₂⁻¹•(c₁•(q*v₁*p)+c₂•(q*v₂*p)):=by
        rw[smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hc,one_smul,neg_smul,sub_neg_eq_add,add_comm]
      rw[h3];exact W.smul_mem _ h
    refine⟨?_,hc2⟩;by_contra hc;apply hv₁;rw[hc2,zero_smul,add_zero]at h;have h3:=W.smul_mem c₁⁻¹ h;rwa [smul_smul,inv_mul_cancel₀ hc,one_smul]at h3
theorem P1 {K A:Type} [Field K][Ring A][Algebra K A][FiniteDimensional K A]
  {n:ℕ}{a:Fin n→ Fin n→ ℕ}(hQ:HasQuiver K A a)(hrep:RepFinite A)
  (hgl:∃d:ℕ,GlDimLE A d):Q0 K A≤ n*n*((2*n+1)*(2*n+1)):=by
 obtain⟨e,hid,horth,hsum,hs,ho,-⟩:=hQ;obtain⟨d,hd⟩:=hgl;choose t htJ hpt htp hcomm hgen hz using VR hrep hd e hid horth hsum hs ho;have hx:∀j i,∃x,∀v,∃(c:K) (y z:A),e j*v*e i=c•x+t j*(e j*y*e i)+e j*z*e i*t i:=by
  intro j i;by_cases h:i=j
  ·subst h;refine⟨e i,fun v=>?_⟩;obtain⟨c,y,hy⟩:=hgen i v;exact⟨c,0,y,by rw[hy];simp⟩
  ·exact X8 hrep (hid i).1 (hid j).1 (hid i).2 (hid j).2 (hs i) (hs j) (ho i j h)
    (htJ i) (htp i) (hgen i) (htJ j) (hpt j) (hcomm j) (hgen j)
 choose x hx using hx;let F:(Fin n × Fin n) × (Fin (2*n+1) × Fin (2*n+1))→ A:=fun r =>
  t r.1.1 ^ (r.2.1:ℕ)*x r.1.1 r.1.2*t r.1.2 ^ (r.2.2:ℕ)
 have hcorner:∀j i v,e j*v*e i∈Q4 K (Set.range F):=by
  intro j i v;have h1:=XB (K:=K) (x:=x j i) (hz j) (hz i) (fun w=>∃y,w=e j*y*e i) (by
   rintro w ⟨y,rfl⟩;obtain⟨c,y',z',h⟩:=hx j i y;exact⟨c,_,_,⟨y',rfl⟩,⟨z',rfl⟩,h⟩) _ ⟨v,rfl⟩
  refine Submodule.span_mono ?_ h1;rintro _ ⟨r,rfl⟩;exact⟨((j,i),r),rfl⟩
 have htop:Q4 K (Set.range F)=⊤:=by
  rw[eq_top_iff];intro v _;have h1:v=∑ j,∑ i,e j*v*e i:=by
   calc v=(∑ j,e j)*v*(∑ i,e i):=by rw[hsum,one_mul,mul_one]
    _=_:=by simp only[Finset.sum_mul,Finset.mul_sum];exact Finset.sum_comm
  rw[h1];exact Submodule.sum_mem _ fun j _=>Submodule.sum_mem _ fun i _=>hcorner j i v
 have hcard:=finrank_range_le_card (R:=K) F;rw[Set.finrank,htop,finrank_top]at hcard;simpa using hcard
def NO (K A:Type) [Field K][Ring A][Algebra K A]:Prop :=∃(m:ℕ) (b:Fin m→ A),LinearIndependent K b∧Q4 K (Set.range b)=⊤ ∧∀i j,b i*b j=0∨∃k,b i*b j=b k
lemma UD {K A B ι:Type} [Field K][Ring A][Algebra K A][Ring B][Algebra K B]
  (b:Module.Basis ι K A)(b':Module.Basis ι K B)
  (h:∀i j,b.repr (b i*b j)=b'.repr (b' i*b' j)):Nonempty (A ≃ₐ[K] B):=by
 let f:A ≃ₗ[K] B:=b.repr.trans b'.repr.symm;have hf:∀i,f (b i)=b' i:=fun i=>by simp[f]
 have hbil:(LinearMap.mul K A).compr₂ f.toLinearMap =
   (LinearMap.mul K B).compl₁₂ f.toLinearMap f.toLinearMap:=by
  refine b.ext fun i=>b.ext fun j=>?_;change f (b i*b j)=f (b i)*f (b j);rw[hf,hf];change b'.repr.symm (b.repr (b i*b j))=_;rw[h,LinearEquiv.symm_apply_apply]
 have hm:∀x y,f (x*y)=f x*f y:=fun x y=>LinearMap.congr_fun₂ hbil x y;have h1:f 1=1:=by
  obtain⟨u,hu⟩:=f.surjective 1;have h2:=hm u 1;rw[mul_one,hu,one_mul]at h2;exact h2.symm
 exact⟨AlgEquiv.ofLinearEquiv f h1 hm⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5a3f0ba655d8c6f67c153102fb6bf3c0c545cf0c/reductions/mo-348340.R1.lean (via LTS Wiki)
lemma PV {K:Type} [Field K]{T:Type} [Finite T](P:AlgCat.{0} K→ T→ Prop)
  (same:∀B C c,P B c→ P C c→ Nonempty (B ≃ₐ[K] C)) :
  ∃(N:ℕ) (B:Fin N→ AlgCat.{0} K),∀A:AlgCat.{0} K,(∃c,P A c)→ ∃k,Nonempty (A ≃ₐ[K] B k):=by
 obtain⟨N,⟨e⟩⟩:=Finite.exists_equiv_fin {c // ∃B,P B c};refine⟨N,fun k=>(e.symm k).2.choose,fun A ⟨c,hc⟩=>⟨e ⟨c,A,hc⟩,?_⟩⟩;exact same _ _ (e.symm (e ⟨c,A,hc⟩)).1 (by simpa using hc)
  (e.symm (e ⟨c,A,hc⟩)).2.choose_spec
theorem U8 (K:Type) [Field K][Finite K](D:ℕ) :
  ∃(N:ℕ) (B:Fin N→ AlgCat.{0} K),∀(A:Type) [Ring A] [Algebra K A] [FiniteDimensional K A],Q0 K A≤ D→ ∃k,Nonempty (A ≃ₐ[K] B k):=by
 obtain⟨N,B,hB⟩:=PV (K:=K)
  (T:=Σ m:Fin (D+1),Fin m.val→ Fin m.val→ Fin m.val→ K)
  (fun B c=>∃b:Module.Basis (Fin c.1.val) K B,∀i j l,b.repr (b i*b j) l=c.2 i j l) (by
   rintro B C c ⟨b,hb⟩ ⟨b',hb'⟩;exact UD b b' fun i j=>Finsupp.ext fun l=>(hb i j l).trans (hb' i j l).symm)
 refine⟨N,B,fun A _ _ _ hD=>hB (AlgCat.of K A) ?_⟩;exact⟨⟨⟨Q0 K A,Nat.lt_succ_of_le hD⟩,fun i j l =>
  (Module.finBasis K A).repr (Module.finBasis K A i*Module.finBasis K A j) l⟩,Module.finBasis K A,fun _ _ _=>rfl⟩
theorem U6:∀(K:Type) [Field K][Finite K](n:ℕ)(a:Fin n→ Fin n→ ℕ),∃(N:ℕ) (B:Fin N→ AlgCat.{0} K),∀(A:Type) [Ring A] [Algebra K A] [FiniteDimensional K A],HasQuiver K A a → RepFinite A→ (∃d:ℕ,GlDimLE A d)→ ∃k,Nonempty (A ≃ₐ[K] B k):=by
 intro K _ _ n a;obtain⟨N,B,hB⟩:=U8 K (n*n*((2*n+1)*(2*n+1)));exact⟨N,B,fun A _ _ _ hQ hrep hgl=>hB A (P1 hQ hrep hgl)⟩
theorem VJ:∀(K:Type) [Field K](D:ℕ),∃(N:ℕ) (B:Fin N→ AlgCat.{0} K),∀(A:Type) [Ring A] [Algebra K A] [FiniteDimensional K A],NO K A → Q0 K A≤ D→ ∃k,Nonempty (A ≃ₐ[K] B k):=by
 intro K _ D;obtain⟨N,B,hB⟩:=PV (K:=K)
  (T:=Σ m:Fin (D+1),Fin m.val→ Fin m.val→ Option (Fin m.val))
  (fun B c=>∃b:Module.Basis (Fin c.1.val) K B,∀i j,b i*b j=(c.2 i j).elim 0 b) (by
   rintro B C c ⟨b,hb⟩ ⟨b',hb'⟩;refine UD b b' fun i j=>?_;rw[hb,hb'];rcases c.2 i j with _|k <;> simp)
 refine⟨N,B,fun A _ _ _ ⟨m,b,hli,hsp,hmul⟩ hD=>hB (AlgCat.of K A) ?_⟩;let b':Module.Basis (Fin m) K A:=Module.Basis.mk hli hsp.ge;have hm:m≤ D:=by rwa [Module.finrank_eq_card_basis b',Fintype.card_fin]at hD
 have hex:∀i j,∃o:Option (Fin m),b i*b j=o.elim 0 b:=by
  intro i j;rcases hmul i j with h|⟨k,h⟩;exacts[⟨none,h⟩,⟨some k,h⟩]
 choose o ho using hex;have hb:⇑b'=b:=Module.Basis.coe_mk hli hsp.ge;refine⟨⟨⟨m,Nat.lt_succ_of_le hm⟩,o⟩,b',fun i j=>?_⟩;change b' i*b' j=(o i j).elim 0 b';rw[hb];exact ho i j
theorem VB
  (H:∀(K:Type) [Field K][Infinite K](n:ℕ)(a:Fin n→ Fin n→ ℕ),QuiverConnected a → ∀(A:Type) [Ring A] [Algebra K A] [FiniteDimensional K A],HasQuiver K A a → RepFinite A→ (∃d:ℕ,GlDimLE A d)→ NO K A) :
  type_of% @OMA.S_mo_348340.main:=by
 intro K _ n a ha;rcases finite_or_infinite K with hK|hK
 ·exact U6 K n a
 ·obtain⟨N,B,hB⟩:=VJ K (n*n*((2*n+1)*(2*n+1)));exact⟨N,B,fun A _ _ _ hQ hrep hgl =>
   hB A (H K n a ha A hQ hrep hgl) (P1 hQ hrep hgl)⟩
theorem X9 {T:Type*}{ι:Type*} [Finite ι](P:T→ Prop)(R:ι→ T→ Prop)
  (E:T→ T→ Prop)(h1:∀t,P t→ ∃i,R i t)(h2:∀i t t',R i t→ R i t'→ E t t') :
  ∃(N:ℕ) (B:Fin N→ T),∀t,P t→ ∃k,E t (B k):=by
 classical
 let S:={i // ∃t,R i t};refine⟨Nat.card S,fun k=>((Finite.equivFin S).symm k).2.choose,fun t ht=>?_⟩;obtain⟨i,hi⟩:=h1 t ht;refine⟨Finite.equivFin S ⟨i,t,hi⟩,h2 i _ _ hi ?_⟩
 beta_reduce
 rw[Equiv.symm_apply_apply];exact(⟨t,hi⟩:∃t,R i t).choose_spec
theorem U7 {A C:Type} [Ring A][Ring C](f:A →+* C)
  (hf:Q5 f)(hrep:RepFinite A):RepFinite C:=by
 obtain⟨n,X,hX⟩:=hrep;refine X9 (T:=ModuleCat.{0} C) (ι:=Fin n) (fun M=>Q1 C M∧IsIndecomposable C M)
  (fun i M=>∃g:M ≃+ X i,∀a m,g (f a•m)=a•g m) (fun M M'=>Nonempty (M ≃ₗ[C] M'))
  ?_ ?_ |>.imp fun N=>Exists.imp fun B h M h1 h2=>h M ⟨h1,h2⟩
 ·rintro M ⟨h1,hn,h2⟩;let _:Module A M:=Module.compHom M f;have hsm:∀(a:A) (m:M),a•m=f a•m:=fun _ _=>rfl;have hfin:Q1 A M:=by
   obtain⟨S,hS⟩:=h1;refine⟨S,?_⟩;rw[eq_top_iff];intro x _;have hx:x∈Q4 C (S:Set M):=hS▸QR
   induction hx using Submodule.span_induction with
   | mem x h=>exact Submodule.subset_span h
   | zero=>exact Submodule.zero_mem _
   | add x y _ _ hx hy=>exact QW _ (hx trivial) (hy trivial)
   | smul c x _ hx =>
    obtain⟨a,rfl⟩:=hf c;exact QJ _ a (hx trivial)
  have hind:IsIndecomposable A M:=by
   refine⟨hn,fun N₁ N₂ hc=>?_⟩;let F:Submodule A M→ Submodule C M:=fun N =>
    {carrier:=N
     add_mem':=N.add_mem
     zero_mem':=N.zero_mem
     smul_mem':=fun c x hx=>by
      obtain⟨a,rfl⟩:=hf c;exact N.smul_mem a hx }
   have hF:∀N x,x∈F N↔x∈N:=fun _ _=>Iff.rfl;have hb:∀N,F N=⊥→ N=⊥:=fun N h=>by
    rw[eq_bot_iff];intro x hx
    have:x∈F N:=hx
    rw[h]at this;exact(QI A).mpr ((QI C).mp this)
   have hc':IsCompl (F N₁) (F N₂):=by
    refine IsCompl.of_eq ?_ ?_
    ·rw[eq_bot_iff];intro x hx;have hx':x∈N₁⊓N₂:=⟨hx.1,hx.2⟩;rw[hc.inf_eq_bot]at hx';exact(QI C).mpr ((QI A).mp hx')
    ·rw[eq_top_iff];intro x _;have hx':x∈N₁⊔N₂:=hc.sup_eq_top▸QR;obtain⟨y,hy,z,hz,rfl⟩:=Submodule.mem_sup.mp hx';exact Submodule.mem_sup.mpr ⟨y,hy,z,hz,rfl⟩
   exact(h2 _ _ hc').imp (hb _) (hb _)
  obtain⟨i,⟨u⟩⟩:=hX (ModuleCat.of A M) hfin hind;exact⟨i,u.toAddEquiv,fun a m=>u.map_smul a m⟩
 ·rintro i M M' ⟨g,hg⟩ ⟨g',hg'⟩;refine⟨{ (g.trans g'.symm)with map_smul':=fun c m=>?_ }⟩;obtain⟨a,rfl⟩:=hf c;apply g'.injective;simp[hg,hg']
def JX {A:Type} [Ring A](ρ σ:ℕ→ A)(k:ℕ)(M:Type) [AddCommGroup M][Module A M]
  (m₀:M):Prop :=∃m:ℕ→ M,m 0=m₀∧(∀i < k,ρ i•m i=σ (i+1)•m (i+1))∧m k=0
def JT {A:Type} [Ring A](ρ σ:ℕ→ A)(j:ℕ)(M:Type) [AddCommGroup M]
  [Module A M]:Prop :=∃m₀:M,JX ρ σ (j+1) M m₀∧¬JX ρ σ j M m₀
theorem LB {A:Type} [Ring A]{ρ σ:ℕ→ A}{k:ℕ}{M N:Type} [AddCommGroup M]
  [Module A M][AddCommGroup N][Module A N](f:M →ₗ[A] N){m₀:M}
  (h:JX ρ σ k M m₀):JX ρ σ k N (f m₀):=by
 obtain⟨m,h0,h1,h2⟩:=h;refine⟨fun i=>f (m i),by simp[h0],fun i hi=>?_,by simp[h2]⟩
 simp only[←map_smul,h1 i hi]
theorem UE {A:Type} [Ring A]{ρ σ:ℕ→ A}{k:ℕ}{M:Type} [AddCommGroup M]
  [Module A M]{a b:M}(ha:JX ρ σ k M a)(hb:JX ρ σ k M b) :
  JX ρ σ k M (a+b):=by
 obtain⟨m,h0,h1,h2⟩:=ha;obtain⟨m',h0',h1',h2'⟩:=hb;refine⟨fun i=>m i+m' i,by simp[h0,h0'],fun i hi=>?_,by simp[h2,h2']⟩
 simp only[smul_add,h1 i hi,h1' i hi]
theorem XC {A:Type} [Ring A]{ρ σ:ℕ→ A}{k:ℕ}{M:Type} [AddCommGroup M]
  [Module A M]{a:M}(ha:JX ρ σ k M a):JX ρ σ (k+1) M a:=by
 obtain⟨m,h0,h1,h2⟩:=ha;refine⟨fun i=>if i≤ k then m i else 0,by simp[h0],fun i hi=>?_,by simp⟩
 rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h|rfl
 ·simp only[h.le,if_true,Nat.succ_le_of_lt h,h1 i h]
 ·simp[h2]
theorem U9 {A:Type} [Ring A]{ρ σ:ℕ→ A}{j:ℕ}{M N:Type} [AddCommGroup M]
  [Module A M][AddCommGroup N][Module A N](f:M ≃ₗ[A] N)(h:JT ρ σ j M) :
  JT ρ σ j N:=by
 obtain⟨m,h1,h2⟩:=h;refine⟨f m,LB f.toLinearMap h1,fun h3=>h2 ?_⟩;simpa using LB f.symm.toLinearMap h3
theorem WK {K A:Type} [Field K][Ring A][Algebra K A][FiniteDimensional K A]
  {ρ σ:ℕ→ A}{j:ℕ}(d:ℕ):∀(M:Type) [AddCommGroup M][Module A M][Module K M]
  [IsScalarTower K A M][Q1 A M],Q0 K M≤ d→ JT ρ σ j M → ∃(N:Type) (_:AddCommGroup N) (_:Module A N),Q1 A N ∧IsIndecomposable A N∧JT ρ σ j N:=by
 induction d with
 | zero =>
  intro M _ _ _ _ _ hd ⟨m,_,h2⟩
  have:Q1 K M:=Module.Finite.trans A M
  have:Subsingleton M:=Module.finrank_zero_iff.1 (Nat.le_zero.1 hd)
  exact absurd ⟨fun _=>0,Subsingleton.elim _ _,by simp,rfl⟩ h2
 | succ d ih =>
  intro M _ _ _ _ _ hd hs
  have:Q1 K M:=Module.Finite.trans A M
  have:IsNoetherianRing A:=IsNoetherianRing.of_finite K A
  by_cases hi:IsIndecomposable A M
  ·exact⟨M,_,_,‹_›,hi,hs⟩
  obtain⟨m,h1,h2⟩:=hs;have hnt:Nontrivial M:=by
   by_contra h;rw[not_nontrivial_iff_subsingleton]at h;exact h2 ⟨fun _=>0,Subsingleton.elim _ _,by simp,rfl⟩
  simp only[IsIndecomposable,hnt,true_and,not_forall,not_or]at hi;obtain⟨N₁,N₂,hc,hN₁,hN₂⟩:=hi;have key:∀N N':Submodule A M,IsCompl N N'→ N'≠⊥→ Q0 K N≤ d:=by
   intro N N' hc hN';have hlt:N.restrictScalars K < ⊤:=by
    rw[lt_top_iff_ne_top];intro h
    have:N=⊤:=by
     rw[eq_top_iff];intro x _
     have:x∈N.restrictScalars K:=h▸QR
     exact this
    exact hN' (by simpa[this]using hc.inf_eq_bot)
   have h3:Q0 K N < Q0 K M:=Submodule.finrank_lt hlt.ne;omega
  by_cases hz:JT ρ σ j N₁
  ·exact ih N₁ (key _ _ hc hN₂) hz
  by_cases hz':JT ρ σ j N₂
  ·exact ih N₂ (key _ _ hc.symm hN₁) hz'
  simp only[JT,not_exists,not_and,not_not]at hz hz';refine absurd ?_ h2;have e1:=LB N₁.subtype (hz _ (LB (N₁.projectionOnto N₂ hc) h1));have e2:=LB N₂.subtype (hz' _ (LB (N₂.projectionOnto N₁ hc.symm) h1));have e3:=UE e1 e2;have e4:N₁.subtype (N₁.projectionOnto N₂ hc m)+N₂.subtype (N₂.projectionOnto N₁ hc.symm m)
    = m:=Submodule.projection_add_projection_eq_self hc m
  rwa [e4]at e3
theorem WL {K A:Type} [Field K][Ring A][Algebra K A]
  {ρ σ:ℕ→ A}(M:Type) [AddCommGroup M][Module A M][Module K M]
  [IsScalarTower K A M][Q1 K M](S:Finset ℕ)
  (hS:∀j∈S,JT ρ σ j M):S.card≤ Q0 K M:=by
 have hsm:∀(c:K) (k:ℕ) (a:M),JX ρ σ k M a→ JX ρ σ k M (c•a):=by
  intro c k a ⟨m,h0,h1,h2⟩;have hc:∀(r:A) (x:M),r•c•x=c•r•x:=fun r x=>by rw[←algebraMap_smul A c x,←algebraMap_smul A c (r•x),smul_smul,smul_smul,Algebra.commutes]
  exact⟨fun i=>c•m i,by simp[h0],fun i hi=>by simp only[hc,h1 i hi],by simp[h2]⟩
 let Z:ℕ→ Submodule K M:=fun k =>
  {carrier:={a|JX ρ σ k M a}
   add_mem':=fun ha hb=>UE ha hb
   zero_mem':=⟨fun _=>0,rfl,by simp,rfl⟩
   smul_mem':=fun c a ha=>hsm c k a ha }
 have hle:∀k,Z k≤ Z (k+1):=fun k a ha=>XC ha;have h:∀k,(S.filter (· < k)).card≤ Q0 K (Z k):=by
  intro k
  induction k with
  | zero=>simp
  | succ k ih =>
   by_cases hk:k∈S
   ·have hlt:Z k < Z (k+1):=by
     refine lt_of_le_of_ne (hle k) fun he=>?_;obtain⟨a,h1,h2⟩:=hS k hk
     have:a∈Z (k+1):=h1
     rw[←he]at this;exact h2 this
    have h1:=QU hlt;have h2:S.filter (· < k+1) ⊆ insert k (S.filter (· < k)):=by
     intro x;simp only[Finset.mem_filter,Finset.mem_insert];intro hx;by_cases x=k <;> [left;right] <;> first|assumption|exact⟨hx.1,by omega⟩
    have h3:=(Finset.card_le_card h2).trans (Finset.card_insert_le _ _);omega
   ·have h2:S.filter (· < k+1) ⊆ S.filter (· < k):=by
     intro x;simp only[Finset.mem_filter];intro hx;exact⟨hx.1,lt_of_le_of_ne (Nat.lt_succ_iff.1 hx.2) fun h=>hk (h▸hx.1)⟩
    exact(Finset.card_le_card h2).trans (ih.trans (Submodule.finrank_mono (hle k)))
 have h1:=h (S.sup id+1);have h2:S.filter (· < S.sup id+1)=S:=by
  refine Finset.filter_true_of_mem fun x hx=>Nat.lt_succ_of_le ?_;exact Finset.le_sup (f:=id) hx
 rw[h2]at h1;exact h1.trans (Submodule.finrank_le _)
theorem WM {K A:Type} [Field K][Ring A][Algebra K A][FiniteDimensional K A]
  (hrep:RepFinite A):∃L:ℕ,∀(ρ σ:ℕ→ A)(S:Finset ℕ),(∀j∈S,∃(M:Type)(_:AddCommGroup M)(_:Module A M),Q1 A M ∧JT ρ σ j M)→ S.card≤ L:=by
 classical
 obtain⟨n,X,hX⟩:=hrep;let _:∀i,Module K (X i):=fun i=>Module.compHom (X i) (algebraMap K A);have hT:∀i,IsScalarTower K A (X i):=fun i=>⟨fun a b m=>by
  change (a•b)•m=algebraMap K A a•(b•m);rw[Algebra.smul_def,mul_smul]⟩
 refine⟨∑ i,Q0 K (X i),fun ρ σ S hS=>?_⟩;have h1:∀j∈S,∃i,Q1 A (X i)∧JT ρ σ j (X i):=by
  intro j hj;obtain⟨M,_,_,hf,hs⟩:=hS j hj;let _:Module K M:=Module.compHom M (algebraMap K A)
  have:IsScalarTower K A M:=⟨fun a b m=>by
   change (a•b)•m=algebraMap K A a•(b•m);rw[Algebra.smul_def,mul_smul]⟩
  obtain⟨N,_,_,hf',hi,hs'⟩:=WK (K:=K) (Q0 K M) M le_rfl hs;obtain⟨i,⟨e⟩⟩:=hX (ModuleCat.of A N) hf' hi;exact⟨i,Module.Finite.equiv e,U9 e hs'⟩
 have h2:S ⊆ Finset.univ.biUnion fun i:Fin n =>
   S.filter fun j=>Q1 A (X i)∧JT ρ σ j (X i):=by
  intro j hj;obtain⟨i,hi⟩:=h1 j hj;simp only[Finset.mem_biUnion,QV,true_and,Finset.mem_filter];exact⟨i,hj,hi⟩
 refine(Finset.card_le_card h2).trans (Finset.card_biUnion_le.trans
  (Finset.sum_le_sum fun i _=>?_))
 by_cases hf:Q1 A (X i)
 ·have:Q1 K (X i):=Module.Finite.trans A (X i)
  exact WL (K:=K) (X i) _ fun j hj=>(Finset.mem_filter.1 hj).2.2
 ·simp[hf]
theorem XD {K A:Type} [Field K][Ring A][Algebra K A]{ρ σ:ℕ→ A}(j:ℕ)
  (c h h':ℕ→ A →ₗ[K] K)(hc:c 0 1=1)(hcρ:∀i≤ j,∀a,c i (a*ρ i)=0)
  (hcσ:∀i≤ j,∀a,c i (a*σ i)=0)(h1:∀i < j,∀a,h i (ρ i*a)=c i a)
  (h2:∀i < j,∀a,h' i (ρ i*a)=0)(h3:∀i < j,∀a,h i (σ (i+1)*a)=0)
  (h4:∀i < j,∀a,h' i (σ (i+1)*a)=c (i+1) a)
  (h5:∀i < j,∀a,h i (a*σ i)=0)(h6:∀i < j,∀a,h' i (a*ρ (i+1))=0)
  (h7:∀i < j,∀a,h i (a*ρ i)=h' i (a*σ (i+1))) :
  ∃(M:Type) (_:AddCommGroup M) (_:Module A M),Q1 A M ∧JT ρ σ j M:=by
 classical
 let N:Submodule A (ℕ→ A) :=
  {carrier:={v|∀a,(∀i≤ j,c i (a*v i)=0) ∧∀i < j,h i (a*v i)+h' i (a*v (i+1))=0}
   add_mem':=by
    intro v w hv hw a;refine⟨fun i hi=>?_,fun i hi=>?_⟩
    ·simp[mul_add,(hv a).1 i hi,(hw a).1 i hi]
    ·have e1:=(hv a).2 i hi;have e2:=(hw a).2 i hi;simp only[Pi.add_apply,mul_add,map_add]
     linear_combination e1+e2
   zero_mem':=by intro a;simp
   smul_mem':=by
    intro b v hv a;simpa only[Pi.smul_apply,smul_eq_mul,QA]using hv (a*b) }
 have hN:∀v,v∈N↔∀a,(∀i≤ j,c i (a*v i)=0) ∧∀i < j,h i (a*v i)+h' i (a*v (i+1))=0:=fun v=>Iff.rfl;let u:ℕ→ ℕ→ A:=fun i=>Pi.single i 1;have hrel:∀i < j,ρ i•u i - σ (i+1)•u (i+1)∈N:=by
  intro i hi;rw[hN];intro a;refine⟨fun l hl=>?_,fun l hl=>?_⟩
  ·by_cases e1:l=i
   ·subst e1;simp[u,hcρ l hl]
   ·by_cases e2:l=i+1
    ·subst e2;simp[u,hcσ (i+1) hl]
    ·simp[u,e1,e2]
  ·by_cases e1:l=i
   ·subst e1;simp[u,h7 l hl]
   ·by_cases e2:l=i+1
    ·subst e2;simp[u,h5 (i+1) hl,Pi.single_eq_of_ne (show i+1+1≠i by omega)]
    ·by_cases e3:l+1=i
     ·subst e3;simp[u,h6 l hl,Pi.single_eq_of_ne (show l≠l+1+1 by omega)]
     ·simp[u,e1,e2,e3]
 have hlast:ρ j•u j∈N:=by
  rw[hN];intro a;refine⟨fun l hl=>?_,fun l hl=>?_⟩
  ·by_cases e1:l=j
   ·subst e1;simp[u,hcρ l hl]
   ·simp[u,e1]
  ·by_cases e3:l+1=j
   ·subst e3;simp[u,h6 l hl]
   ·simp[u,hl.ne,e3]
 let X:Submodule A ((ℕ→ A) ⧸ N):=Q4 A (N.mkQ '' (u '' Set.Iic j));have hX:∀i≤ j,N.mkQ (u i)∈X:=fun i hi =>
  Submodule.subset_span ⟨_,⟨i,hi,rfl⟩,rfl⟩
 refine⟨X,inferInstance,inferInstance,Module.Finite.span_of_finite A (((Set.finite_Iic j).image u).image _),⟨N.mkQ (u 0),hX 0 (Nat.zero_le _)⟩,⟨fun i=>if hi:i≤ j then ⟨N.mkQ (u i),hX i hi⟩ else 0,by simp,fun i hi=>?_,by simp⟩,?_⟩
 ·rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi'|rfl
  ·simp only[hi'.le,Nat.succ_le_of_lt hi',dif_pos];refine Subtype.ext ?_;simp only[Submodule.coe_smul,←map_smul];rw[←sub_eq_zero,←map_sub,Submodule.mkQ_apply,QP];exact hrel i hi'
  ·refine Subtype.ext ?_;simp only[le_refl,dif_pos,Submodule.coe_smul,←map_smul,Nat.not_succ_le_self,dif_neg,not_false_eq_true,smul_zero,Submodule.coe_zero];rw[Submodule.mkQ_apply,QP];exact hlast
 ·rintro⟨m,e0,e1,e2⟩;have hv:∀i,∃v:ℕ→ A,N.mkQ v=(m i:(ℕ→ A) ⧸ N):=fun i=>N.mkQ_surjective _;choose v hv using hv;have hstep:∀i≤ j,c 0 1=c i (v i i):=by
   intro i
   induction i with
   | zero =>
    intro _;have e3:v 0 - u 0∈N:=by rw[←QP,←Submodule.mkQ_apply,map_sub,hv,e0,sub_self]
    have e4:=((hN _).1 e3 1).1 0 (Nat.zero_le _);simp only[u,one_mul,Pi.sub_apply,Pi.single_eq_same,map_sub]at e4;exact(sub_eq_zero.1 e4).symm
   | succ i ih =>
    intro hi;rw[ih (by omega)]
    have hi':i < j:=hi;have e3:ρ i•v i - σ (i+1)•v (i+1)∈N:=by rw[←QP,←Submodule.mkQ_apply,map_sub,map_smul,map_smul,hv,hv,←Submodule.coe_smul,←Submodule.coe_smul,e1 i hi',sub_self]
    have e4:=((hN _).1 e3 1).2 i hi';simp only[one_mul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,h1 i hi',h2 i hi',h3 i hi',h4 i hi']at e4
    linear_combination e4
  have e3:v j∈N:=by rw[←QP,←Submodule.mkQ_apply,hv,e2];rfl
  have e4:=((hN _).1 e3 1).1 j le_rfl;rw[one_mul,←hstep j le_rfl,hc]at e4;exact one_ne_zero e4
theorem J7 {A:Type} [Ring A]{e:A}(he:e*e=e)(h:e∈QZ A) :
  e=0:=by
 have h1:e∈Ideal.jacobson (⊥:Ideal A):=by rwa [Ideal.jacobson_bot]
 obtain⟨z,hz⟩:=Ideal.exists_mul_sub_mem_of_sub_one_mem_jacobson (1 - e)
  (I:=(⊥:Ideal A)) (by simpa using h1)
 have h2:z*(1 - e)=1:=by simpa[sub_eq_zero]using hz
 calc e=z*(1 - e)*e:=by rw[h2,one_mul]
  _=0:=by rw[QA,sub_mul,one_mul,he,sub_self,mul_zero]
theorem UF {K A:Type} [Field K][Ring A][Algebra K A]{r s u:A}
  (H:∀j₁∈QZ A,∀j₂∈QZ A,∀a b:A,r≠j₁*r+r*j₂+a*s+u*b) :
  ∃g:A →ₗ[K] K,g r=1∧(∀j∈QZ A,g (j*r)=0) ∧(∀j∈QZ A,g (r*j)=0)∧(∀a,g (a*s)=0)∧∀b,g (u*b)=0:=by
 let W:Submodule K A:=((radK K A).map (Q7 K r) ⊔
  (radK K A).map (Q6 K r))⊔Q3 (Q7 K s) ⊔
  Q3 (Q6 K u)
 have hr:r∉W:=by
  intro h;obtain⟨y,hy,z,⟨b,rfl⟩,hz⟩:=Submodule.mem_sup.1 h;obtain⟨y',hy',z',⟨a,rfl⟩,rfl⟩:=Submodule.mem_sup.1 hy;obtain⟨_,⟨j₁,hj₁,rfl⟩,_,⟨j₂,hj₂,rfl⟩,rfl⟩:=Submodule.mem_sup.1 hy';exact H j₁ hj₁ j₂ hj₂ a b (by simpa using hz.symm)
 obtain⟨f,hf,hW⟩:=Submodule.exists_le_ker_of_notMem hr;have hW':∀w∈W,(f r)⁻¹*f w=0:=fun w hw=>by rw[LinearMap.mem_ker.1 (hW hw),mul_zero]
 refine⟨(f r)⁻¹•f,by simp[hf],fun j hj=>hW' _ ?_,fun j hj=>hW' _ ?_,fun a=>hW' _ ?_,fun b=>hW' _ ?_⟩
 ·exact QH (QH (QH ⟨j,hj,rfl⟩))
 ·exact QH (QH (QK ⟨j,hj,rfl⟩))
 ·exact QH (QK ⟨a,rfl⟩)
 ·exact QK ⟨b,rfl⟩
theorem VE {K A:Type} [Field K][Ring A][Algebra K A][FiniteDimensional K A]
  (hrep:RepFinite A):∃L:ℕ,∀(k:ℕ)(x t ρ σ:ℕ→ A),(∀i,x i*x i=x i∧x i≠0∧∀a,∃c:K,x i*a*x i - c•x i∈QZ A) → (∀i,t i*t i=t i∧∀a,∃c:K,t i*a*t i - c•t i∈QZ A) → (∀i,ρ i∈QZ A∧t i*ρ i=ρ i∧ρ i*x i=ρ i) → (∀i,σ i∈QZ A∧t i*σ (i+1)=σ (i+1)∧σ i*x i=σ i) → (∀i < k,∀j₁∈QZ A,∀j₂∈QZ A,∀a b:A,ρ i≠j₁*ρ i+ρ i*j₂+a*σ i+σ (i+1)*b) → (∀i < k,∀j₁∈QZ A,∀j₂∈QZ A,∀a b:A,σ (i+1)≠j₁*σ (i+1)+σ (i+1)*j₂+a*ρ (i+1)+ρ i*b)→ k≤ L:=by
 obtain⟨L,hL⟩:=WM (K:=K) hrep;refine⟨L,fun k x t ρ σ hx ht hρ hσ H1 H2=>?_⟩;have hstrict:∀j∈Finset.range k,∃(M:Type) (_:AddCommGroup M) (_:Module A M),Q1 A M∧JT ρ σ j M:=by
  intro j hj;have hjk:j < k:=Finset.mem_range.1 hj;have hf:∀i,∃f:A →ₗ[K] K,f (x i)=1∧∀y∈QZ A,f y=0:=by
   intro i;have hn:x i∉radK K A:=by
    intro h;exact(hx i).2.1 (J7 (hx i).1 h)
   obtain⟨f,hf,hW⟩:=Submodule.exists_le_ker_of_notMem hn;refine⟨(f (x i))⁻¹•f,by simp[hf],fun y hy=>?_⟩
   have:f y=0:=LinearMap.mem_ker.1 (hW hy)
   simp[this]
  choose f hf hfJ using hf;have hg:∀i,∃g:A →ₗ[K] K,i < k→ g (ρ i)=1 ∧(∀j∈QZ A,g (j*ρ i)=0)∧(∀j∈QZ A,g (ρ i*j)=0) ∧(∀a,g (a*σ i)=0)∧∀b,g (σ (i+1)*b)=0:=by
   intro i;by_cases hi:i < k
   ·obtain⟨g,hg⟩:=UF (K:=K) (H1 i hi);exact⟨g,fun _=>hg⟩
   ·exact⟨0,fun h=>absurd h hi⟩
  have hg':∀i,∃g:A →ₗ[K] K,i < k→ g (σ (i+1))=1 ∧(∀j∈QZ A,g (j*σ (i+1))=0) ∧(∀j∈QZ A,g (σ (i+1)*j)=0) ∧(∀a,g (a*ρ (i+1))=0)∧∀b,g (ρ i*b)=0:=by
   intro i;by_cases hi:i < k
   ·obtain⟨g,hg⟩:=UF (K:=K) (H2 i hi);exact⟨g,fun _=>hg⟩
   ·exact⟨0,fun h=>absurd h hi⟩
  choose g hg using hg;choose g' hg' using hg';let T:A→ A→ A →ₗ[K] A:=fun p q =>
   (Q6 K p).comp (Q7 K q)
  have hT:∀p q a,T p q a=p*(a*q):=fun _ _ _=>rfl;have hJl:∀(a:A) {y:A},y∈QZ A→ a*y∈QZ A :=fun a y hy=>Ideal.mul_mem_left _ a hy;have hJr:∀(a:A) {y:A},y∈QZ A→ y*a∈QZ A :=fun a y hy=>Ideal.mul_mem_right a _ hy;have hval:∀i a (e:K),x i*a*x i - e•x i∈QZ A → f i (x i*(a*x i))=e:=by
   intro i a e he
   have:=hfJ i _ he
   rwa [map_sub,map_smul,hf i,smul_eq_mul,mul_one,sub_eq_zero,QA]at this
  refine XD (K:=K) j (fun i=>(f i).comp (T (x i) (x i)))
   (fun i=>(g i).comp (T (t i) (x i))) (fun i=>(g' i).comp (T (t i) (x (i+1))))
   ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>simp only[QN,hT]
  ·rw[one_mul,(hx 0).1,hf]
  ·intro i _ a;exact hfJ i _ (hJl _ (hJr _ (hJl _ (hρ i).1)))
  ·intro i _ a;exact hfJ i _ (hJl _ (hJr _ (hJl _ (hσ i).1)))
  ·intro i hi a;obtain⟨e,he⟩:=(hx i).2.2 a;obtain⟨g1,-,g3,-,-⟩:=hg i (hi.trans hjk);rw[hval i a e he];have h1:=g3 _ he;have h2:ρ i*(x i*a*x i - e•x i)=t i*(ρ i*a*x i) - e•ρ i:=by rw[mul_sub,QG,(hρ i).2.2,←QA,←QA,(hρ i).2.2,←QA,←QA,(hρ i).2.1]
   rwa [h2,map_sub,map_smul,g1,smul_eq_mul,mul_one,sub_eq_zero]at h1
  ·intro i hi a
   have:=(hg' i (hi.trans hjk)).2.2.2.2 (a*x (i+1))
   rw[←(hρ i).2.1]at this;simpa only[QA]using this
  ·intro i hi a
   have:=(hg i (hi.trans hjk)).2.2.2.2 (a*x i)
   rw[←(hσ i).2.1]at this;simpa only[QA]using this
  ·intro i hi a;obtain⟨e,he⟩:=(hx (i+1)).2.2 a;obtain⟨g1,-,g3,-,-⟩:=hg' i (hi.trans hjk);rw[hval (i+1) a e he];have h1:=g3 _ he;have h2:σ (i+1)*(x (i+1)*a*x (i+1) - e•x (i+1)) =
     t i*(σ (i+1)*a*x (i+1)) - e•σ (i+1):=by
    rw[mul_sub,QG,(hσ (i+1)).2.2,←QA,←QA,(hσ (i+1)).2.2,←QA,←QA,(hσ i).2.1]
   rwa [h2,map_sub,map_smul,g1,smul_eq_mul,mul_one,sub_eq_zero]at h1
  ·intro i hi a
   have:=(hg i (hi.trans hjk)).2.2.2.1 (t i*a)
   rw[←(hσ i).2.2]at this;simpa only[QA]using this
  ·intro i hi a
   have:=(hg' i (hi.trans hjk)).2.2.2.1 (t i*a)
   rw[←(hρ (i+1)).2.2]at this;simpa only[QA]using this
  ·intro i hi a;obtain⟨e,he⟩:=(ht i).2 a;obtain⟨g1,g2,-,-,-⟩:=hg i (hi.trans hjk);obtain⟨g1',g2',-,-,-⟩:=hg' i (hi.trans hjk);have h1:=g2 _ he;have h2:=g2' _ he;have h3:(t i*a*t i - e•t i)*ρ i=t i*(a*ρ i*x i) - e•ρ i:=by rw[sub_mul,QF,(hρ i).2.1,QA,(hρ i).2.1,QA a,(hρ i).2.2,mul_assoc]
   have h4:(t i*a*t i - e•t i)*σ (i+1) =
     t i*(a*σ (i+1)*x (i+1)) - e•σ (i+1):=by
    rw[sub_mul,QF,(hσ i).2.1,QA,(hσ i).2.1,QA a,(hσ (i+1)).2.2,QA]
   rw[h3,map_sub,map_smul,g1,sub_eq_zero]at h1;rw[h4,map_sub,map_smul,g1',sub_eq_zero]at h2;rw[h1,h2]
 simpa using hL ρ σ (Finset.range k) hstrict
structure Ray (S:Type) [SemigroupWithZero S] where
 N:S→ Prop
 N_mul:∀{a b:S},N a→ N b→ a*b≠0→ N (a*b)
 id_mul:∀{g b:S},¬N g→ g*b≠0→ g*b=b
 mul_id:∀{g b:S},¬N g→ b*g≠0→ b*g=b
 Y9:∀{a:S},a≠0→ ∃e,¬N e∧e*a=a
 Y3:∀{a:S},a≠0→ ∃e,¬N e∧a*e=a
 YH:∀{a b c:S},a*b=a*c→ a*b≠0→ b=c
 YE:∀{a b c:S},a*c=b*c→ a*c≠0→ a=b
namespace Ray
variable {S:Type} [SemigroupWithZero S](R:Ray S)
def Q9 (w:S):Prop:=R.N w∧∀a b,R.N a→ R.N b→ w≠a*b
def YD:S × S→ S × S→ Prop :=Relation.EqvGen fun p q=>∃a b c,R.N a∧R.N b∧R.N c∧p=(a,b*c)∧q=(a*b,c)
def Cd (i:ℕ)(a b:S):Prop :=(Odd i→ ∀g,a≠b*g∧b≠a*g)∧(Even i→ ∀g,a≠g*b∧b≠g*a)
def Jn (i:ℕ)(a b:S):Prop :=(Odd i→ ∃e,¬R.N e∧e*a=a∧e*b=b)∧(Even i→ ∃e,¬R.N e∧a*e=a∧b*e=b)
variable {R} in
theorem KW {a b u v:S}(h:a*u=b*v)(h0:a*u≠0) :
  ∃e,¬R.N e∧e*a=a∧e*b=b:=by
 obtain⟨e,he,h1⟩:=R.Y9 h0;refine⟨e,he,R.YE (c:=u) ?_ ?_,R.YE (c:=v) ?_ ?_⟩
 ·rw[QA,h1]
 ·rwa [QA,h1]
 ·rw[QA,←h,h1]
 ·rwa [QA,←h,h1]
variable {R} in
theorem J8 {a b u v:S}(h:u*a=v*b)(h0:u*a≠0) :
  ∃e,¬R.N e∧a*e=a∧b*e=b:=by
 obtain⟨e,he,h1⟩:=R.Y3 h0;refine⟨e,he,R.YH (a:=u) ?_ ?_,R.YH (a:=v) ?_ ?_⟩
 ·rw[←QA,h1]
 ·rwa [←QA,h1]
 ·rw[←QA,←h,h1]
 ·rwa [←QA,←h,h1]
variable {R} in
theorem L3 {a b u:S}(h:a*u≠0)(h':b*u≠0) :
  ∃e,¬R.N e∧a*e=a∧b*e=b:=by
 obtain⟨e,he,h1⟩:=R.Y9 (QC h);refine⟨e,he,R.YE (c:=u) ?_ ?_,R.YE (c:=u) ?_ ?_⟩ <;>rw[QA,h1] <;> assumption
theorem JE {a b c:S}(ha:R.N a)(hb:R.N b)(hc:R.N c) :
  R.YD (a,b*c) (a*b,c):=Relation.EqvGen.rel _ _ ⟨a,b,c,ha,hb,hc,rfl,rfl⟩
theorem TE {V:S→ Prop}(hV:∀a b,a*b≠0→ V (a*b)→ V a∧V b)
  {n:ℕ}{ρ:ℕ→ S}(hN:∀i,1≤ i→ i≤ n→ R.N (ρ i))
  (heff:∀j,1≤ j→ j≤ n→ ∀r w,R.Q9 w→ V r→ V w→ R.Jn j r w → ((Odd j∧∃q,R.N q∧r=q*ρ j)∨(Even j∧∃p,R.N p∧r=ρ j*p)∨j=n∧r=ρ n) → (1 < j→ Cd (j - 1) (ρ (j - 1)) r)→ Cd j r w→ False)
  {m w₂ w':S}(hm:m≠0)(hmV:V m)(h₂:R.Q9 w₂)(e₂:w₂*w'=m)
  {j:ℕ}(hjn:j≤ n)(hj:1≤ j)(hodd:Odd j){q p:S}(hp:R.N p)
  (hq:j < n→ R.N q)(he:q*ρ j*p=m)
  (hrec:1 < j→ Cd (j - 1) (ρ (j - 1)) (q*ρ j)∨R.YD (q*ρ j,p) (w₂,w')) :
  R.YD (q*ρ j,p) (w₂,w'):=by
 by_contra hcon;have hr0:q*ρ j≠0:=QB (he▸hm);have hNr:R.N (q*ρ j):=by
  by_cases h:R.N q
  ·exact R.N_mul h (hN j hj hjn) hr0
  ·rw[R.id_mul h hr0];exact hN j hj hjn
 have hsame:q*ρ j≠w₂:=by
  intro h;rw[h]at he hcon;rw[R.YH (he.trans e₂.symm) (he▸hm)]at hcon;exact hcon (Relation.EqvGen.refl _)
 refine heff j hj hjn (q*ρ j) w₂ h₂ (hV _ p (he▸hm) (he▸hmV)).1
  (hV w₂ w' (e₂▸hm) (e₂▸hmV)).1 ⟨fun _=>KW (he.trans e₂.symm) (he▸hm),fun h=>absurd hodd (Nat.not_odd_iff_even.2 h)⟩ ?_ (fun h=>(hrec h).resolve_right hcon)
  ⟨fun _ g=>⟨fun h=>?_,fun h=>?_⟩,fun h=>absurd hodd (Nat.not_odd_iff_even.2 h)⟩
 ·by_cases h':R.N q
  ·exact Or.inl ⟨hodd,q,h',rfl⟩
  ·have:j=n:=by
    by_contra hne;exact h' (hq (by omega))
   subst this;exact Or.inr (Or.inr ⟨rfl,R.id_mul h' hr0⟩)
 ·by_cases hg:R.N g
  ·have h3:w₂*(g*p)=w₂*w':=by rw[←QA,←h,he,e₂]
   have h4:g*p=w':=R.YH h3 (by rw[h3,e₂];exact hm)
   refine hcon ?_;rw[h,←h4];exact(R.JE h₂.1 hg hp).symm
  ·exact hsame (h.trans (R.mul_id hg (h▸hr0)))
 ·by_cases hg:R.N g
  ·exact h₂.2 _ _ hNr hg h
  ·refine hsame ?_;have h0:q*ρ j*g≠0:=h▸QB (e₂▸hm);exact(R.mul_id hg h0).symm.trans h.symm
theorem V8 {V:S→ Prop}(hV:∀a b,a*b≠0→ V (a*b)→ V a∧V b)
  {n:ℕ}{ρ:ℕ→ S}(hN:∀i,1≤ i→ i≤ n→ R.N (ρ i))
  (heff:∀j,1≤ j→ j≤ n→ ∀r w,R.Q9 w→ V r→ V w→ R.Jn j r w → ((Odd j∧∃q,R.N q∧r=q*ρ j)∨(Even j∧∃p,R.N p∧r=ρ j*p)∨j=n∧r=ρ n) → (1 < j→ Cd (j - 1) (ρ (j - 1)) r)→ Cd j r w→ False)
  {m w₁ w'':S}{t:S × S}(hm:m≠0)(hmV:V m)(h₁:R.Q9 w₁)(e₁:w''*w₁=m)
  {j:ℕ}(hjn:j≤ n)(hj:1≤ j)(heven:Even j){q p:S}
  (hq:R.N q)(hp:j < n→ R.N p)(he:q*(ρ j*p)=m)(hl:R.YD (w'',w₁) t)
  (hrec:1 < j→ Cd (j - 1) (ρ (j - 1)) (ρ j*p)∨R.YD (q,ρ j*p) t) :
  R.YD (q,ρ j*p) t:=by
 by_contra hcon;have hr0:ρ j*p≠0:=QC (he▸hm);have hNr:R.N (ρ j*p):=by
  by_cases h:R.N p
  ·exact R.N_mul (hN j hj hjn) h hr0
  ·rw[R.mul_id h hr0];exact hN j hj hjn
 have hsame:ρ j*p≠w₁:=by
  intro h;rw[h]at he hcon;rw[R.YE (he.trans e₁.symm) (he▸hm)]at hcon;exact hcon hl
 refine heff j hj hjn (ρ j*p) w₁ h₁ (hV q _ (he▸hm) (he▸hmV)).2
  (hV w'' w₁ (e₁▸hm) (e₁▸hmV)).2 ⟨fun h=>absurd heven (Nat.not_even_iff_odd.2 h),fun _=>J8 (he.trans e₁.symm) (he▸hm)⟩ ?_ (fun h=>(hrec h).resolve_right hcon)
  ⟨fun h=>absurd heven (Nat.not_even_iff_odd.2 h),fun _ g=>⟨fun h=>?_,fun h=>?_⟩⟩
 ·by_cases h':R.N p
  ·exact Or.inr (Or.inl ⟨heven,p,h',rfl⟩)
  ·have:j=n:=by
    by_contra hne;exact h' (hp (by omega))
   subst this;exact Or.inr (Or.inr ⟨rfl,R.mul_id h' hr0⟩)
 ·by_cases hg:R.N g
  ·have h3:q*g*w₁=w''*w₁:=by rw[QA,←h,he,e₁]
   have h4:q*g=w'':=R.YE h3 (by rw[h3,e₁];exact hm)
   refine hcon ?_;rw[h];exact(R.JE hq hg h₁.1).trans _ _ _ (h4▸hl)
  ·exact hsame (h.trans (R.id_mul hg (h▸hr0)))
 ·by_cases hg:R.N g
  ·exact h₁.2 _ _ hg hNr h
  ·refine hsame ?_;have h0:g*(ρ j*p)≠0:=h▸QC (e₁▸hm);exact(R.id_mul hg h0).symm.trans h.symm
theorem key {V:S→ Prop}(hV:∀a b,a*b≠0→ V (a*b)→ V a∧V b)
  {n:ℕ}{ρ:ℕ→ S}(hN:∀i,1≤ i→ i≤ n→ R.N (ρ i))
  (hz:∀i,1≤ i→ i < n→ Cd i (ρ i) (ρ (i+1)))
  (heff:∀j,1≤ j→ j≤ n→ ∀r w,R.Q9 w→ V r→ V w→ R.Jn j r w → ((Odd j∧∃q,R.N q∧r=q*ρ j)∨(Even j∧∃p,R.N p∧r=ρ j*p)∨j=n∧r=ρ n) → (1 < j→ Cd (j - 1) (ρ (j - 1)) r)→ Cd j r w→ False)
  {m w₁ w₂ w' w'':S}(hm:m≠0)(hmV:V m)(h₁:R.Q9 w₁)(h₂:R.Q9 w₂)
  (e₂:w₂*w'=m)(e₁:w''*w₁=m)
  (hl:R.YD (w'',w₁) (w₂,w'))(j:ℕ)(hj:1≤ j)(hjn:j≤ n) :
  (Odd j→ ∀q p,R.N p→ (j < n→ R.N q)→ q*ρ j*p=m → R.YD (q*ρ j,p) (w₂,w')) ∧(Even j→ ∀q p,R.N q→ (j < n→ R.N p)→ q*(ρ j*p)=m → R.YD (q,ρ j*p) (w₂,w')):=by
 induction j,hj using Nat.le_induction with
 | base =>
  refine⟨fun hodd q p hp hq he=>?_,fun h=>absurd h (by decide)⟩
  exact R.TE hV hN heff hm hmV h₂ e₂ hjn le_rfl hodd hp hq he
   fun h=>absurd h (lt_irrefl 1)
 | succ j hj ih =>
  obtain⟨ih₁,ih₂⟩:=ih (by omega)
  refine⟨fun hodd q p hp hq he=>?_,fun heven q p hq hp he=>?_⟩
  ·refine R.TE hV hN heff hm hmV h₂ e₂ hjn (by omega) hodd hp hq he fun _=>?_
   have hev:Even j:=by
    rcases Nat.even_or_odd j with h|h
    ·exact h
    ·exact absurd hodd (Nat.not_odd_iff_even.2 h.add_one)
   have hq0:q*ρ (j+1)≠0:=QB (he▸hm);by_contra hcon
   have:∃g,q*ρ (j+1)=g*ρ j:=by
    by_contra hg;refine hcon (Or.inl ⟨fun h=>absurd hev (Nat.not_even_iff_odd.2 h),fun _ g=>⟨?_,?_⟩⟩)
    ·rw[←QA];exact((hz j hj (by omega)).2 hev _).1
    ·exact fun h=>hg ⟨g,h⟩
   obtain⟨g,hg⟩:=this;have hNg:R.N g:=by
    by_contra h;rw[R.id_mul h (hg▸hq0)]at hg;exact((hz j hj (by omega)).2 hev q).1 hg.symm
   refine hcon (Or.inr ?_);have h3:g*(ρ j*p)=m:=by rw[←QA,←hg,he]
   rw[hg];exact(R.JE hNg (hN j hj (by omega)) hp).symm.trans _ _ _
    (ih₂ hev g p hNg (fun _=>hp) h3)
  ·refine R.V8 hV hN heff hm hmV h₁ e₁ hjn (by omega) heven hq hp he hl fun _=>?_
   have hod:Odd j:=by
    rcases Nat.even_or_odd j with h|h
    ·exact absurd heven (Nat.not_even_iff_odd.2 h.add_one)
    ·exact h
   have hq0:ρ (j+1)*p≠0:=QC (he▸hm);by_contra hcon
   have:∃g,ρ (j+1)*p=ρ j*g:=by
    by_contra hg;refine hcon (Or.inl ⟨fun _ g=>⟨?_,?_⟩,fun h=>absurd hod (Nat.not_odd_iff_even.2 h)⟩)
    ·rw[QA];exact((hz j hj (by omega)).1 hod _).1
    ·exact fun h=>hg ⟨g,h⟩
   obtain⟨g,hg⟩:=this;have hNg:R.N g:=by
    by_contra h;rw[R.mul_id h (hg▸hq0)]at hg;exact((hz j hj (by omega)).1 hod p).1 hg.symm
   refine hcon (Or.inr ?_);have h3:q*ρ j*g=m:=by rw[QA,←hg,he]
   rw[hg];exact(R.JE hq (hN j hj (by omega)) hNg).trans _ _ _
    (ih₁ hod q g hNg (fun _=>hq) h3)
section Holonomy
variable {X I G:Type} [CommGroup G](T:I→ Set X)(c:I→ X→ X→ G)
def JF:ℕ→ X→ X→ G→ Prop
 | 0,s,s',h=>s=s'∧h=1
 | n+1,s,s'',h=>∃μ s' h',s∈T μ∧s'∈T μ∧JF n s' s'' h'∧h=c μ s s'*h'
variable {T c}
theorem JF.append {n m:ℕ}:∀{s s' s'':X}{h h':G},JF T c n s s' h → JF T c m s' s'' h'→ JF T c (n+m) s s'' (h*h'):=by
 induction n with
 | zero =>
  rintro s s' s'' h h' ⟨rfl,rfl⟩ h2;simpa using h2
 | succ n ih =>
  rintro s s' s'' h h' ⟨μ,t,k,h1,h2,h3,rfl⟩ h4;rw[Nat.succ_add];exact⟨μ,t,k*h',h1,h2,ih h3 h4,QA _ _ _⟩
theorem JF.edge {μ:I}{s s':X}(hs:s∈T μ)(hs':s'∈T μ) :
  JF T c 1 s s' (c μ s s'):=⟨μ,s',1,hs,hs',⟨rfl,rfl⟩,(mul_one _).symm⟩
theorem holonomy (le:I→ I→ Prop)
  (hc:∀μ,∀s∈T μ,∀s'∈T μ,∀s''∈T μ,c μ s s'*c μ s' s''=c μ s s'')
  (hT:∀μ ν,le μ ν→ T μ ⊆ T ν)
  (hle:∀μ ν,le μ ν→ ∀s∈T μ,∀s'∈T μ,c μ s s'=c ν s s')
  (hinf:¬∃(s:ℕ→ X)(μ:ℕ→ I),∀i,s i∈T (μ i)∧s (i+1)∈T (μ i) ∧s i≠s (i+1)∧¬le (μ i) (μ (i+1))∧¬le (μ (i+1)) (μ i)) :
  ∃f:X→ G,∀μ,∀s∈T μ,∀s'∈T μ,c μ s s'=f s*(f s')⁻¹:=by
 classical
 have hone:∀μ,∀s∈T μ,c μ s s=1:=fun μ s hs=>by simpa using hc μ s hs s hs s hs
 have hinv:∀{n:ℕ} {s s':X} {h:G},JF T c n s s' h→ JF T c n s' s h⁻¹:=by
  intro n
  induction n with
  | zero=>rintro s s' h ⟨rfl,rfl⟩;exact⟨rfl,by simp⟩
  | succ n ih =>
   rintro s s' h ⟨μ,t,k,h1,h2,h3,rfl⟩;have h4:=(ih h3).append (JF.edge (c:=c) h2 h1);have h5:c μ t s=(c μ s t)⁻¹:=by rw[eq_inv_iff_mul_eq_one,hc μ t h2 s h1 t h2,hone μ t h2]
   rwa [h5,←mul_inv_rev]at h4
 have hclosed:∀(n:ℕ) (s:X) (h:G),JF T c n s s h→ h=1:=by
  by_contra hcon;push Not at hcon;let Q:ℕ→ Prop:=fun n=>∃s h,JF T c n s s h∧h≠1;have hQ:∃n,Q n:=hcon;obtain⟨n,hn,hmin⟩:∃n,Q n∧∀m < n,¬Q m :=⟨Nat.find hQ,Nat.find_spec hQ,fun m hm=>Nat.find_min hQ hm⟩;obtain⟨s₀,h₀,hw₀,hh₀⟩:=hn;obtain _|k:=n
  ·exact hh₀ hw₀.2
  let St:={p:X × I × X // p.1∈T p.2.1∧p.2.2∈T p.2.1 ∧∃h',JF T c k p.2.2 p.1 h'∧c p.2.1 p.1 p.2.2*h'≠1};have hnext:∀p:St,∃q:St,q.1.1=p.1.2.2∧p.1.1≠p.1.2.2 ∧¬le p.1.2.1 q.1.2.1∧¬le q.1.2.1 p.1.2.1:=by
   rintro⟨⟨s,μ,s'⟩,hs,hs',h',hw,hne⟩
   dsimp only at hs hs' hw hne
   obtain _|l:=k
   ·obtain⟨rfl,rfl⟩:=hw;exact absurd (by rw[hone μ _ hs,one_mul]) hne
   have hw':=hw;obtain⟨μ',s'',h'',h1,h2,h3,rfl⟩:=hw;refine⟨⟨(s',μ',s''),h1,h2,h''*c μ s s',h3.append (JF.edge hs hs'),?_⟩,rfl,?_,?_,?_⟩
   ·dsimp only
    intro h;exact hne (by rw[←h];ac_rfl)
   ·dsimp only
    rintro rfl;refine hmin (l+1) (by omega) ⟨s,_,hw',?_⟩
    rwa [hone μ s hs,one_mul]at hne
   ·dsimp only
    intro h;refine hmin (l+1) (by omega) ⟨s,_,⟨μ',s'',h'',hT _ _ h hs,h2,h3,rfl⟩,?_⟩
    rwa [hle _ _ h s hs s' hs',←QA,hc μ' s (hT _ _ h hs) s' h1 s'' h2]at hne
   ·dsimp only
    intro h;refine hmin (l+1) (by omega) ⟨s,_,⟨μ,s'',h'',hs,hT _ _ h h2,h3,rfl⟩,?_⟩
    rwa [hle _ _ h s' h1 s'' h2,←QA,hc μ s hs s' hs' s'' (hT _ _ h h2)]at hne
  choose nx hnx using hnext;obtain⟨μ,s',h',h1,h2,h3,rfl⟩:=hw₀;let st:ℕ→ St:=fun i=>nx^[i] ⟨(s₀,μ,s'),h1,h2,h',h3,hh₀⟩;have hst:∀i,st (i+1)=nx (st i):=fun i=>Function.iterate_succ_apply' _ _ _;refine hinf ⟨fun i=>(st i).1.1,fun i=>(st i).1.2.1,fun i=>?_⟩;obtain⟨e1,e2,e3,e4⟩:=hnx (st i);simp only[hst i];exact⟨(st i).2.1,e1▸(st i).2.2.1,e1▸e2,e3,e4⟩
 let r:Setoid X :=
  {r:=fun s s'=>∃n h,JF T c n s s' h
   iseqv:=⟨fun s=>⟨0,1,rfl,rfl⟩,fun⟨n,h,hw⟩=>⟨n,_,hinv hw⟩,fun⟨_,_,hw⟩ ⟨_,_,hw'⟩=>⟨_,_,hw.append hw'⟩⟩ }
 have hrep:∀s:X,∃(h:G) (n:ℕ),JF T c n s (Quotient.mk r s).out h:=fun s=>by
  obtain⟨n,h,hw⟩:=(Quotient.exact (Quotient.out_eq (Quotient.mk r s)).symm:r.r s _);exact⟨h,n,hw⟩
 choose f n hf using hrep;refine⟨f,fun μ s hs s' hs'=>?_⟩;have h1:Quotient.mk r s=Quotient.mk r s' :=Quotient.sound ⟨1,_,JF.edge (c:=c) hs hs'⟩;have h2:=hf s;rw[h1]at h2;have h3:=hclosed _ _ _ (((JF.edge (c:=c) hs hs').append (hf s')).append (hinv h2));rw[mul_inv_eq_one]at h3;rw[←h3,mul_inv_cancel_right]
end Holonomy
section Rescale
variable {G:Type} [CommGroup G]
def Df (c:S→ S→ G)(f:S→ G)(a b:S):G:=c a b*(f a)⁻¹*(f b)⁻¹*f (a*b)
def YO (T:Set S)(μ:S):Prop :=∃t∈T,μ=t∨(∃a,R.N a∧μ=a*t)∨(∃b,R.N b∧μ=t*b) ∨
  ∃a b,R.N a∧R.N b∧μ=a*t*b
theorem VO {H:Type} [AddCommGroup H]{x y z w a b e ab be m:H}
  (e1:x+-a+-b+ab=0)(e2:y+-b+-e+be=0)(e3:x+z=y+w) :
  w+-a+-be+m=z+-ab+-e+m:=by
 have hx:x=a+b - ab:=by rw[←sub_eq_zero,←e1];abel
 have hy:y=b+e - be:=by rw[←sub_eq_zero,←e2];abel
 have hw:w=x+z - y:=by rw[e3];abel
 rw[hw,hx,hy];abel
theorem XE {x y z w a b e ab be m:G}(e1:x*a⁻¹*b⁻¹*ab=1)
  (e2:y*b⁻¹*e⁻¹*be=1)(e3:x*z=y*w) :
  w*a⁻¹*be⁻¹*m=z*ab⁻¹*e⁻¹*m :=VO (H:=Additive G) e1 e2 e3
theorem K8 {c:S→ S→ G}{f:S→ G}{d:S→ ℕ}{V:S→ Prop}
  (hd:∀a b,R.N a→ R.N b→ a*b≠0→ d a < d (a*b)∧d b < d (a*b))
  (hV:∀a b,a*b≠0→ V (a*b)→ V a∧V b)
  (hc:∀a b e,R.N a→ R.N b→ R.N e→ a*b*e≠0 → c a b*c (a*b) e=c b e*c a (b*e)) {k:ℕ}
  (hf:∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b)→ d (a*b) < k→ Df c f a b=1)
  {μ:S}(h0:μ≠0)(hμ:V μ)(hk:d μ≤ k){p q:S × S}(hl:R.YD p q) :
  (p.1*p.2=μ↔q.1*q.2=μ)∧(p.1*p.2=μ→ Df c f p.1 p.2=Df c f q.1 q.2):=by
 induction hl with
 | rel p q h =>
  obtain⟨a,b,e,ha,hb,he,rfl,rfl⟩:=h;refine⟨by simp only[QA],fun h=>?_⟩
  dsimp only at h ⊢
  have h':a*b*e=μ:=by rw[QA,h]
  have h1:a*b≠0:=QB (h'▸h0);have h2:b*e≠0:=QC (h▸h0);have e1:=hf a b ha hb h1 (hV _ _ (h'▸h0) (h'▸hμ)).1
   (lt_of_lt_of_le (h'▸(hd _ _ (R.N_mul ha hb h1) he (h'▸h0)).1) hk)
  have e2:=hf b e hb he h2 (hV _ _ (h▸h0) (h▸hμ)).2
   (lt_of_lt_of_le (h▸(hd _ _ ha (R.N_mul hb he h2) (h▸h0)).2) hk)
  have e3:=hc a b e ha hb he (h'▸h0);unfold Df at e1 e2 ⊢;rw[h,h'];exact XE e1 e2 e3
 | refl p=>exact⟨Iff.rfl,fun _=>rfl⟩
 | symm p q _ ih=>exact⟨ih.1.symm,fun h=>(ih.2 (ih.1.2 h)).symm⟩
 | trans p q r _ _ ih₁ ih₂ =>
  exact⟨ih₁.1.trans ih₂.1,fun h=>(ih₁.2 h).trans (ih₂.2 (ih₁.1.1 h))⟩
theorem absorb {c:S→ S→ G}{f:S→ G}{d:S→ ℕ}{V:S→ Prop}
  (hd:∀a b,R.N a→ R.N b→ a*b≠0→ d a < d (a*b)∧d b < d (a*b)){k:ℕ}
  (hf:∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b)→ d (a*b) < k→ Df c f a b=1)
  (hk:∀a b a' b',R.N a→ R.N b→ R.N a'→ R.N b'→ a*b≠0→ V (a*b) → d (a*b)=k→ a*b=a'*b'→ Df c f a b=Df c f a' b') :
  ∃f':S→ G,(∀μ,f' μ=f μ∨∃a b,R.N a∧R.N b∧a*b=μ∧μ≠0∧V μ∧d μ=k ∧f' μ=f μ*(Df c f a b)⁻¹)∧(∀μ,R.Q9 μ→ f' μ=f μ) ∧∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b)→ d (a*b) < k+1→ Df c f' a b=1:=by
 classical
 let F:S→ Prop:=fun μ=>∃p:S × S,R.N p.1∧R.N p.2∧p.1*p.2=μ∧μ≠0∧V μ ∧d μ=k;let f':S→ G:=fun μ=>if h:F μ then f μ*(Df c f h.choose.1 h.choose.2)⁻¹ else f μ
 have hne:∀μ,¬F μ→ f' μ=f μ:=fun μ h=>dif_neg h;have hlow:∀μ,d μ≠k→ f' μ=f μ:=fun μ h=>hne μ fun⟨_,_,_,_,_,_,h'⟩=>h h';refine⟨f',fun μ=>?_,fun μ hμ=>hne μ ?_,fun a b ha hb h0 hV hlt=>?_⟩
 ·by_cases h:F μ
  ·have h1:=h.choose_spec;exact Or.inr ⟨_,_,h1.1,h1.2.1,h1.2.2.1,h1.2.2.2.1,h1.2.2.2.2.1,h1.2.2.2.2.2,dif_pos h⟩
  ·exact Or.inl (hne μ h)
 ·rintro⟨p,h1,h2,h3,-⟩;exact hμ.2 _ _ h1 h2 h3.symm
 ·obtain⟨da,db⟩:=hd a b ha hb h0;have ea:f' a=f a:=hlow a (by omega)
  have eb:f' b=f b:=hlow b (by omega)
  rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h|h
  ·have:=hf a b ha hb h0 hV h
   unfold Df at this ⊢;rwa [ea,eb,hlow _ (by omega)]
  ·have hF:F (a*b):=⟨(a,b),ha,hb,rfl,h0,hV,h⟩;have h1:=hF.choose_spec;have h2:f' (a*b)=f (a*b)*(Df c f hF.choose.1 hF.choose.2)⁻¹:=dif_pos hF;rw[←hk a b _ _ ha hb h1.1 h1.2.1 h0 hV h h1.2.2.1.symm]at h2;have h3:Df c f' a b=Df c f a b*(Df c f a b)⁻¹:=by
    conv_lhs=>unfold Df
    rw[ea,eb,h2,←QA];rfl
   rw[h3,mul_inv_cancel]
variable {R}
theorem LJ {T:Set S}{a b:S}(ha:R.YO T a)(hb:R.N b)(h0:a*b≠0) :
  R.YO T (a*b):=by
 obtain⟨t,ht,h|⟨x,hx,h⟩|⟨y,hy,h⟩|⟨x,y,hx,hy,h⟩⟩:=ha <;> subst h
 ·exact⟨a,ht,Or.inr (Or.inr (Or.inl ⟨b,hb,rfl⟩))⟩
 ·exact⟨t,ht,Or.inr (Or.inr (Or.inr ⟨x,b,hx,hb,rfl⟩))⟩
 ·refine⟨t,ht,Or.inr (Or.inr (Or.inl ⟨y*b,R.N_mul hy hb ?_,QA _ _ _⟩))⟩;rw[QA]at h0;exact QC h0
 ·refine⟨t,ht,Or.inr (Or.inr (Or.inr ⟨x,y*b,hx,R.N_mul hy hb ?_,QA _ _ _⟩))⟩;rw[QA]at h0;exact QC h0
theorem LW {T:Set S}{a b:S}(hb:R.YO T b)(ha:R.N a)(h0:a*b≠0) :
  R.YO T (a*b):=by
 obtain⟨t,ht,h|⟨x,hx,h⟩|⟨y,hy,h⟩|⟨x,y,hx,hy,h⟩⟩:=hb <;> subst h
 ·exact⟨b,ht,Or.inr (Or.inl ⟨a,ha,rfl⟩)⟩
 ·refine⟨t,ht,Or.inr (Or.inl ⟨a*x,R.N_mul ha hx ?_,(QA _ _ _).symm⟩)⟩;rw[←QA]at h0;exact QB h0
 ·exact⟨t,ht,Or.inr (Or.inr (Or.inr ⟨a,y,ha,hy,(QA _ _ _).symm⟩))⟩
 ·refine⟨t,ht,Or.inr (Or.inr (Or.inr ⟨a*x,y,R.N_mul ha hx ?_,hy,by
   simp only[QA]⟩))⟩
  rw[←QA,←QA]at h0;exact QB (QB h0)
theorem LV {d:S→ ℕ}
  (hd:∀a b,R.N a→ R.N b→ a*b≠0→ d a < d (a*b)∧d b < d (a*b)) :
  ∀(k:ℕ) (b:S),d b≤ k→ R.N b→ b≠0 → R.Q9 b∨∃a s,R.N a∧R.Q9 s∧b=a*s:=by
 intro k
 induction k with
 | zero =>
  intro b hk hb h0;refine Or.inl ⟨hb,fun x y hx hy h=>?_⟩
  have:=(hd x y hx hy (h▸h0)).1
  rw[←h]at this;omega
 | succ k ih =>
  intro b hk hb h0;by_cases h:R.Q9 b
  ·exact Or.inl h
  simp only[Q9,hb,true_and,not_forall,not_not]at h;obtain⟨x,y,hx,hy,h⟩:=h;have hxy:=h▸h0;have h2:=(hd x y hx hy hxy).2;rw[←h]at h2;rcases ih y (by omega) hy (QC hxy)with h3|⟨a,s,ha,hs,rfl⟩
  ·exact Or.inr ⟨x,y,hx,h3,h⟩
  ·have h4:x*a*s≠0:=by rwa [QA]
   exact Or.inr ⟨x*a,s,R.N_mul hx ha (QB h4),hs,by rw[h,QA]⟩
theorem K4 {d:S→ ℕ}
  (hd:∀a b,R.N a→ R.N b→ a*b≠0→ d a < d (a*b)∧d b < d (a*b))
  {a b:S}(ha:R.N a)(hb:R.N b)(h0:a*b≠0) :
  ∃q s,R.N q∧R.Q9 s∧q*s=a*b∧R.YD (a,b) (q,s):=by
 rcases LV hd _ b le_rfl hb (QC h0)with h|⟨x,s,hx,hs,rfl⟩
 ·exact⟨a,b,ha,h,rfl,Relation.EqvGen.refl _⟩
 ·have h4:a*x*s≠0:=by rwa [QA]
  exact⟨a*x,s,R.N_mul ha hx (QB h4),hs,QA _ _ _,R.JE ha hx hs.1⟩
theorem step {c:S→ S→ G}{f φ:S→ G}{d:S→ ℕ}{V:S→ Prop}{T:Set S}
  (hd:∀a b,R.N a→ R.N b→ a*b≠0→ d a < d (a*b)∧d b < d (a*b))
  (hV:∀a b,a*b≠0→ V (a*b)→ V a∧V b)
  (hc:∀a b e,R.N a→ R.N b→ R.N e→ a*b*e≠0 → c a b*c (a*b) e=c b e*c a (b*e)) {m:ℕ}
  (hstar:∀q s,R.N q→ R.N s→ R.YO T q→ q*s≠0→ V (q*s)→ ∀a b,R.N a→ R.N b → a*b=q*s→ R.YD (q,s) (a,b))
  (hφ₁:∀s∉T,φ s=1)
  (hφ:∀q s q' s',R.N q→ R.Q9 s→ R.N q'→ R.Q9 s'→ q*s=q'*s'→ q*s≠0 → V (q*s)→ d (q*s)≤ m→ R.YO T (q*s)→ ¬R.YD (q,s) (q',s') → Df c f q s*(φ s)⁻¹=Df c f q' s'*(φ s')⁻¹)
  (hf:∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b)→ d (a*b) < m∨¬R.YO T (a*b) → Df c f a b=1) :
  ∃f':S→ G,∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b) → d (a*b) < m+1∨¬R.YO T (a*b)→ Df c f' a b=1:=by
 classical
 have hTs:∀q s,R.N q→ ¬R.YO T (q*s)→ φ s=1:=fun q s hq h=>hφ₁ s fun hs =>
  h ⟨s,hs,Or.inr (Or.inl ⟨q,hq,rfl⟩)⟩
 have hχ:∀k≤ m,∃χ:S→ G,(∀s,R.Q9 s→ χ s=φ s) ∧(∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b)→ d (a*b) < k → Df (fun _ _=>1) χ a b=1)∧∀μ,V μ→ ¬R.YO T μ→ χ μ=1:=by
  intro k
  induction k with
  | zero =>
   intro _;refine⟨fun s=>if R.Q9 s then φ s else 1,fun s hs=>if_pos hs,fun _ _ _ _ _ _ h=>absurd h (Nat.not_lt_zero _),fun μ _ hμ=>?_⟩
   dsimp only
   split_ifs
   ·exact hφ₁ μ fun h=>hμ ⟨μ,h,Or.inl rfl⟩
   ·rfl
  | succ k ih =>
   intro hk;obtain⟨χ,h1,h2,h3⟩:=ih (by omega)
   obtain⟨χ',g1,g2,g3⟩:=absorb (R:=R) hd h2 (by
    intro a b a' b' ha hb ha' hb' h0 hVab hdk he;by_cases hl:R.YD (a,b) (a',b')
    ·exact(K8 R hd hV (by simp) h2 h0 hVab hdk.le hl).2 rfl
    obtain⟨q,s,hq,hs,e1,l1⟩:=K4 hd ha hb h0;obtain⟨q',s',hq',hs',e2,l2⟩:=K4 hd ha' hb' (he▸h0);have hl':¬R.YD (q,s) (q',s'):=fun h=>hl ((l1.trans _ _ _ h).trans _ _ _ l2.symm);rw[(K8 R hd hV (by simp) h2 h0 hVab hdk.le l1).2 rfl,(K8 R hd hV (by simp) h2 h0 hVab hdk.le l2).2 he.symm]
    have hqT:¬R.YO T q:=fun h=>hl' (hstar q s hq hs.1 h (e1▸h0) (e1▸hVab)
     q' s' hq' hs'.1 (by rw[e1,e2,he]))
    have hqT':¬R.YO T q':=fun h=>hl' (hstar q' s' hq' hs'.1 h (e2▸he▸h0)
     (e2▸he▸hVab) q s hq hs.1 (by rw[e1,e2,he])).symm
    have x1:=h3 q (hV q s (e1▸h0) (e1▸hVab)).1 hqT;have x2:=h3 q' (hV q' s' (e2▸he▸h0) (e2▸he▸hVab)).1 hqT';have x3:φ s=φ s':=by
     by_cases hT:R.YO T (a*b)
     ·have:=hφ q s q' s' hq hs hq' hs' (by rw[e1,e2,he]) (e1▸h0) (e1▸hVab)
       (by rw[e1];omega) (e1▸hT) hl'
      rw[hf q s hq hs.1 (e1▸h0) (e1▸hVab) (Or.inl (by rw[e1];omega)),hf q' s' hq' hs'.1 (e2▸he▸h0) (e2▸he▸hVab)
        (Or.inl (by rw[e2,←he];omega))]at this
      simpa using this
     ·rw[hTs q s hq (e1▸hT),hTs q' s' hq' (e2▸he▸hT)]
    dsimp only
    unfold Df;rw[x1,x2,h1 s hs,h1 s' hs',x3,e1,e2,he])
   refine⟨χ',fun s hs=>(g2 s hs).trans (h1 s hs),g3,fun μ hμ hT=>?_⟩;rcases g1 μ with h|⟨a,b,ha,hb,rfl,h0,-,-,h⟩
   ·rw[h,h3 μ hμ hT]
   ·rw[h];unfold Df;rw[h3 _ hμ hT,h3 a (hV a b h0 hμ).1 fun h=>hT (LJ h hb h0),h3 b (hV a b h0 hμ).2 fun h=>hT (LW h ha h0)];simp
 obtain⟨χ,h1,h2,h3⟩:=hχ m le_rfl;have hD:∀a b,Df c (fun x=>f x*χ x) a b=Df c f a b*Df (fun _ _=>1) χ a b:=by
  intro a b;unfold Df;simp only[mul_inv,one_mul]
  ac_rfl
 have hlow:∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b)→ d (a*b) < m → Df c (fun x=>f x*χ x) a b=1:=fun a b ha hb h0 hVab h=>by rw[hD,hf a b ha hb h0 hVab (Or.inl h),h2 a b ha hb h0 hVab h,one_mul]
 have hout:∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b)→ ¬R.YO T (a*b) → Df c (fun x=>f x*χ x) a b=1:=fun a b ha hb h0 hVab hT=>by
  rw[hD,hf a b ha hb h0 hVab (Or.inr hT)];unfold Df;rw[h3 _ hVab hT,h3 a (hV a b h0 hVab).1 fun h=>hT (LJ h hb h0),h3 b (hV a b h0 hVab).2 fun h=>hT (LW h ha h0)];simp
 obtain⟨f',g1,-,g3⟩:=absorb (R:=R) hd hlow (by
  intro a b a' b' ha hb ha' hb' h0 hVab hdk he;by_cases hl:R.YD (a,b) (a',b')
  ·exact(K8 R hd hV hc hlow h0 hVab hdk.le hl).2 rfl
  by_cases hT:R.YO T (a*b)
  swap
  ·rw[hout a b ha hb h0 hVab hT,hout a' b' ha' hb' (he▸h0) (he▸hVab) (he▸hT)]
  obtain⟨q,s,hq,hs,e1,l1⟩:=K4 hd ha hb h0;obtain⟨q',s',hq',hs',e2,l2⟩:=K4 hd ha' hb' (he▸h0);have hl':¬R.YD (q,s) (q',s'):=fun h=>hl ((l1.trans _ _ _ h).trans _ _ _ l2.symm);rw[(K8 R hd hV hc hlow h0 hVab hdk.le l1).2 rfl,(K8 R hd hV hc hlow h0 hVab hdk.le l2).2 he.symm];have hqT:¬R.YO T q:=fun h=>hl' (hstar q s hq hs.1 h (e1▸h0) (e1▸hVab)
   q' s' hq' hs'.1 (by rw[e1,e2,he]))
  have hqT':¬R.YO T q':=fun h=>hl' (hstar q' s' hq' hs'.1 h (e2▸he▸h0)
   (e2▸he▸hVab) q s hq hs.1 (by rw[e1,e2,he])).symm
  have x1:=h3 q (hV q s (e1▸h0) (e1▸hVab)).1 hqT;have x2:=h3 q' (hV q' s' (e2▸he▸h0) (e2▸he▸hVab)).1 hqT';have x3:=hφ q s q' s' hq hs hq' hs' (by rw[e1,e2,he]) (e1▸h0) (e1▸hVab)
   (by rw[e1];omega) (e1▸hT) hl'
  dsimp only
  rw[hD,hD];unfold Df at x3 ⊢;rw[x1,x2,h1 s hs,h1 s' hs'];simp only[inv_one,one_mul];rw[←QA,←QA,x3,e1,e2,he])
 refine⟨f',fun a b ha hb h0 hVab h=>?_⟩;by_cases hT:R.YO T (a*b)
 ·exact g3 a b ha hb h0 hVab (h.resolve_right (not_not.2 hT))
 have hf':∀μ,V μ→ ¬R.YO T μ→ f' μ=f μ:=by
  intro μ hμ hT;rcases g1 μ with h|⟨a,b,ha,hb,rfl,h0,-,-,h⟩
  ·rw[h,h3 μ hμ hT,mul_one]
  ·rw[h,hout a b ha hb h0 hμ hT,inv_one,mul_one,h3 _ hμ hT,mul_one]
 have:=hf a b ha hb h0 hVab (Or.inr hT)
 unfold Df at this ⊢;rwa [hf' _ hVab hT,hf' a (hV a b h0 hVab).1 fun h=>hT (LJ h hb h0),hf' b (hV a b h0 hVab).2 fun h=>hT (LW h ha h0)]
theorem VS {H:Type} [AddCommGroup H]{x y z w a b e ab be m:H}(e3:x+z=y+w) :
  (x+-a+-b+ab)+(z+-ab+-e+m)=(y+-b+-e+be)+(w+-a+-be+m):=by
 have hw:w=x+z - y:=by rw[e3];abel
 rw[hw];abel
theorem VP {c:S→ S→ G}{f:S→ G}{a b e:S}
  (h:c a b*c (a*b) e=c b e*c a (b*e)) :
  Df c f a b*Df c f (a*b) e=Df c f b e*Df c f a (b*e):=by
 unfold Df;rw[←QA a b e];exact VS (H:=Additive G) h
variable (R) in
def First (μ s:S):Prop:=μ≠0∧(μ=s∨∃g,R.N g∧μ=g*s)
theorem First.mul {a b s:S}(h:R.First b s)(ha:R.N a)(h0:a*b≠0) :
  R.First (a*b) s:=by
 obtain⟨hb,rfl|⟨g,hg,rfl⟩⟩:=h
 ·exact⟨h0,Or.inr ⟨a,ha,rfl⟩⟩
 ·have h1:a*g*s≠0:=by rwa [QA]
  exact⟨h0,Or.inr ⟨a*g,R.N_mul ha hg (QB h1),(QA _ _ _).symm⟩⟩
theorem VK {φ:S→ G}{d:S→ ℕ}{V:S→ Prop}{T:Set S}
  (hTa:∀t∈T,R.Q9 t)
  (hd:∀a b,R.N a→ R.N b→ a*b≠0→ d a < d (a*b)∧d b < d (a*b))
  (hV:∀a b,a*b≠0→ V (a*b)→ V a∧V b)
  (hstar:∀q s,R.N q→ R.N s→ R.YO T q→ q*s≠0→ V (q*s)→ ∀a b,R.N a→ R.N b → a*b=q*s→ R.YD (q,s) (a,b))
  (hφ:∀q s q' s',R.N q→ R.Q9 s→ R.N q'→ R.Q9 s'→ q*s=q'*s'→ q*s≠0 → V (q*s)→ ¬R.YO T (q*s)→ φ s=φ s') :
  ∀(k:ℕ) (ν:S),d ν≤ k→ V ν→ (∀t∈T,¬R.First ν t)→ ∀s s',R.Q9 s→ R.Q9 s' → R.First ν s→ R.First ν s'→ φ s=φ s':=by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
  intro ν hk hν hT s s' hs hs' h h';obtain⟨h0,h|⟨g,hg,h⟩⟩:=h
  ·obtain⟨_,h'|⟨g',hg',h'⟩⟩:=h'
   ·rw[←h,←h']
   ·exact absurd (h▸h') (hs.2 _ _ hg' hs'.1)
  obtain⟨_,h'|⟨g',hg',h'⟩⟩:=h'
  ·exact absurd (h'▸h) (hs'.2 _ _ hg hs.1)
  by_cases hh:R.YO T ν
  swap
  ·exact hφ g s g' s' hg hs hg' hs' (h▸h') (h▸h0) (h▸hν) (h▸hh)
  have key:∃q u,R.N q∧R.N u∧R.YO T q∧ν=q*u:=by
   obtain⟨t,ht,e|⟨x,hx,e⟩|⟨y,hy,e⟩|⟨x,y,hx,hy,e⟩⟩:=hh
   ·exact absurd ⟨h0,Or.inl e⟩ (hT t ht)
   ·exact absurd ⟨h0,Or.inr ⟨x,hx,e⟩⟩ (hT t ht)
   ·refine⟨t,y,?_,hy,⟨t,ht,Or.inl rfl⟩,e⟩;exact(hTa t ht).1
   ·refine⟨x*t,y,?_,hy,⟨t,ht,Or.inr (Or.inl ⟨x,hx,rfl⟩)⟩,e⟩;exact R.N_mul hx (hTa t ht).1 (QB (e▸h0))
  obtain⟨q,u,hq,hu,hqT,e⟩:=key;have l1:=hstar q u hq hu hqT (e▸h0) (e▸hν) g s hg hs.1 (h▸e);have l2:=hstar q u hq hu hqT (e▸h0) (e▸hν) g' s' hg' hs'.1 (h'▸e);have hlow:∀a b,R.N a→ R.N b→ a*b=ν→ ∀s s',R.Q9 s→ R.Q9 s' → R.First b s→ R.First b s'→ φ s=φ s':=by
   intro a b ha hb hab s s' hs hs' hf hf';have h1:=(hd a b ha hb (hab▸h0)).2;rw[hab]at h1;exact ih (d b) (by omega) b le_rfl (hV a b (hab▸h0) (hab▸hν)).2
    (fun t ht hft=>hT t ht (hab▸hft.mul ha (hab▸h0))) s s' hs hs' hf hf'
  have hchain:∀p q:S × S,R.YD p q → (R.N p.1∧R.N p.2∧p.1*p.2=ν↔R.N q.1∧R.N q.2∧q.1*q.2=ν) ∧(R.N p.1∧R.N p.2∧p.1*p.2=ν→ ∀s s',R.Q9 s→ R.Q9 s'→ R.First p.2 s → R.First q.2 s'→ φ s=φ s'):=by
   intro p q hl
   induction hl with
   | rel p q hr =>
    obtain⟨a,b,e,ha,hb,he,rfl,rfl⟩:=hr
    dsimp only
    have hiff:a*(b*e)=ν↔a*b*e=ν:=by rw[QA]
    refine⟨⟨fun⟨_,_,h3⟩=>⟨R.N_mul ha hb ?_,he,hiff.1 h3⟩,fun⟨_,_,h3⟩=>⟨ha,R.N_mul hb he ?_,hiff.2 h3⟩⟩,?_⟩
    ·exact QB ((hiff.1 h3).symm▸h0:a*b*e≠0)
    ·exact QC ((hiff.2 h3).symm▸h0:a*(b*e)≠0)
    ·rintro⟨_,h2,h3⟩ s s' hs hs' hf hf';exact hlow a (b*e) ha h2 h3 s s' hs hs' hf (hf'.mul hb hf.1)
   | refl p=>exact⟨Iff.rfl,fun⟨h1,h2,h3⟩=>hlow _ _ h1 h2 h3⟩
   | symm p q _ ih' =>
    exact⟨ih'.1.symm,fun h s s' hs hs' hf hf' =>
     (ih'.2 (ih'.1.2 h) s' s hs' hs hf' hf).symm⟩
   | trans p q r _ _ ih₁ ih₂ =>
    refine⟨ih₁.1.trans ih₂.1,fun h s s' hs hs' hf hf'=>?_⟩;have h2:=ih₁.1.1 h;have hq0:q.2≠0:=QC (h2.2.2.symm▸h0:q.1*q.2≠0);obtain⟨x,hx,hfx⟩:∃x,R.Q9 x∧R.First q.2 x:=by
     rcases LV hd _ q.2 le_rfl h2.2.1 hq0 with h3|⟨a,x,ha,hx,h3⟩
     ·exact⟨_,h3,hq0,Or.inl rfl⟩
     ·exact⟨x,hx,hq0,Or.inr ⟨a,ha,h3⟩⟩
    exact(ih₁.2 h s x hs hx hf hfx).trans (ih₂.2 h2 x s' hx hs' hfx hf')
  exact(hchain _ _ (l1.symm.trans _ _ _ l2)).2 ⟨hg,hs.1,h.symm⟩ s s' hs hs'
   ⟨QC (h▸h0),Or.inl rfl⟩ ⟨QC (h'▸h0),Or.inl rfl⟩
theorem VT {H:Type} [AddCommGroup H]{x y a b k:H}(h:x+-y=a+-b) :
  x+-(a+-k)=y+-(b+-k):=by
 have hx:x=a+-b+y:=by rw[←h];abel
 rw[hx];abel
theorem level {c:S→ S→ G}{f:S→ G}{d:S→ ℕ}{V:S→ Prop}{T:Set S}{ν:S}
  (hTa:∀t∈T,R.Q9 t)
  (hd:∀a b,R.N a→ R.N b→ a*b≠0→ d a < d (a*b)∧d b < d (a*b))
  (hV:∀a b,a*b≠0→ V (a*b)→ V a∧V b)
  (hc:∀a b e,R.N a→ R.N b→ R.N e→ a*b*e≠0 → c a b*c (a*b) e=c b e*c a (b*e)) {m:ℕ}
  (hstar:∀q s,R.N q→ R.N s→ R.YO T q→ q*s≠0→ V (q*s)→ ∀a b,R.N a→ R.N b → a*b=q*s→ R.YD (q,s) (a,b))
  (hν:∀t∈T,¬R.First ν t)(hνV:ν≠0→ V ν)
  (hcomp:∀μ t s,V μ→ t∈T→ R.First μ t→ R.Q9 s→ R.First μ s→ s∈T∨R.First ν s)
  (hfin:¬∃ρ:ℕ→ S,∀i ≥ 1,R.N (ρ i)∧V (ρ i)∧Cd i (ρ i) (ρ (i+1)) ∧R.Jn i (ρ i) (ρ (i+1)))
  (hf:∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b)→ d (a*b) < m∨¬R.YO T (a*b) → Df c f a b=1) :
  ∃f':S→ G,∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b) → d (a*b) < m+1∨¬R.YO T (a*b)→ Df c f' a b=1:=by
 classical
 let I:={μ:S // V μ∧μ≠0∧(d μ≤ m∨¬R.YO T μ)};let F:I→ Set S:=fun μ=>{s|R.Q9 s∧∃g,R.N g∧g*s=μ.1};let δ:I→ S→ G:=fun μ s =>
  if h:∃g,R.N g∧g*s=μ.1 then Df c f h.choose s else 1
 have hδ:∀(μ:I) g s,R.N g→ g*s=μ.1→ δ μ s=Df c f g s:=by
  intro μ g s hg h;have hex:∃g,R.N g∧g*s=μ.1:=⟨g,hg,h⟩;have h1:hex.choose=g:=R.YE (hex.choose_spec.2.trans h.symm)
   (hex.choose_spec.2.symm▸μ.2.2.1)
  have h2:δ μ s=Df c f hex.choose s:=dif_pos hex;rw[h2,h1]
 obtain⟨φ₀,hφ₀⟩:=holonomy (T:=F) (c:=fun μ s s'=>δ μ s*(δ μ s')⁻¹)
  (fun μ κ=>∃g,κ.1=g*μ.1)
  (by intro μ s _ s' _ s'' _;rw[QA,inv_mul_cancel_left])
  (by
   rintro μ κ ⟨g,hg⟩ s ⟨hs,a,ha,has⟩;refine⟨hs,?_⟩;by_cases hN:R.N g
   ·have h0:g*a*s≠0:=by rw[QA,has,←hg];exact κ.2.2.1
    exact⟨g*a,R.N_mul hN ha (QB h0),by rw[QA,has,hg]⟩
   ·exact⟨a,ha,by rw[has,hg,R.id_mul hN (hg▸κ.2.2.1)]⟩)
  (by
   rintro μ κ ⟨g,hg⟩ s ⟨hs,a,ha,has⟩ s' ⟨hs',a',ha',has'⟩;by_cases hN:R.N g
   ·have key:∀a s,R.N a→ R.Q9 s→ a*s=μ.1 → δ κ s=δ μ s*Df c f g μ.1:=by
     intro a s ha hs has;have h0:g*a*s≠0:=by rw[QA,has,←hg];exact κ.2.2.1
     have h1:g*a*s=κ.1:=by rw[QA,has,hg]
     have hga:=QB h0;have hNga:=R.N_mul hN ha hga;have h2:=VP (f:=f) (hc g a s hN ha hs.1 h0);have h3:Df c f g a=1:=by
      refine hf g a hN ha hga (hV _ _ h0 (h1▸κ.2.1)).1 ?_;rcases κ.2.2.2 with h|h
      ·have:=(hd _ _ hNga hs.1 h0).1
       rw[h1]at this;exact Or.inl (by omega)
      ·exact Or.inr fun h'=>h (h1▸LJ h' hs.1 h0)
     rw[h3,one_mul,has]at h2;rw[hδ κ (g*a) s hNga h1,hδ μ a s ha has,h2]
    rw[key a s ha hs has,key a' s' ha' hs' has',mul_inv]
    have:∀x y z:G,x*y⁻¹=x*z*(y⁻¹*z⁻¹):=fun x y z=>by rw[mul_comm y⁻¹,QA,mul_inv_cancel_left]
    exact this _ _ _
   ·have hμκ:μ=κ:=Subtype.ext (by rw[hg,R.id_mul hN (hg▸κ.2.2.1)])
    rw[hμκ])
  (by
   rintro⟨s,μ,h⟩;have h1:∀i,∃q,R.N q∧q*s i=(μ i).1:=fun i=>(h i).1.2;have h2:∀i,∃q,R.N q∧q*s (i+1)=(μ i).1:=fun i=>(h i).2.1.2;choose q hq hqs using h1;choose q' hq' hqs' using h2;have h0:∀i,q i*s i≠0:=fun i=>(hqs i).symm▸(μ i).2.2.1;have h0':∀i,q' i*s (i+1)≠0:=fun i=>(hqs' i).symm▸(μ i).2.2.1;have hsV:∀i,V (q i)∧V (q' i):=fun i =>
    ⟨(hV _ _ (h0 i) ((hqs i).symm▸(μ i).2.1)).1,(hV _ _ (h0' i) ((hqs' i).symm▸(μ i).2.1)).1⟩
   have hno:∀{a b x y g:S},R.Q9 x→ R.Q9 y→ x≠y→ b*y=a*x→ a*x≠0 → a≠b*g:=by
    rintro a b x y g hx hy hxy he hne rfl;rw[QA]at he hne;have h3:y=g*x:=R.YH he (he▸hne);by_cases hg:R.N g
    ·exact hy.2 _ _ hg hx.1 h3
    ·exact hxy (h3.trans (R.id_mul hg (QC hne))).symm
   refine hfin ⟨fun i=>if i % 2=1 then q (i / 2) else q' (i / 2 - 1),fun i hi=>?_⟩
   rcases Nat.even_or_odd' i with⟨j,rfl|rfl⟩
   ·obtain⟨l,rfl⟩:∃l,j=l+1:=⟨j - 1,by omega⟩
    have e1:(2*(l+1)) % 2=0:=by omega
    have e2:2*(l+1) / 2 - 1=l:=by omega
    have e3:(2*(l+1)+1) % 2=1:=by omega
    have e4:(2*(l+1)+1) / 2=l+1:=by omega
    have hev:Even (2*(l+1)):=even_two_mul _;simp only[e1,e2,e3,e4,if_true,zero_ne_one,if_false];refine⟨hq' l,(hsV l).2,⟨fun h=>absurd hev (Nat.not_even_iff_odd.2 h),fun _ g=>⟨fun h3=>?_,fun h3=>?_⟩⟩,⟨fun h=>absurd hev (Nat.not_even_iff_odd.2 h),fun _=>L3 (h0' l) (h0 (l+1))⟩⟩
    ·exact(h l).2.2.2.2 ⟨g,by rw[←hqs' l,←hqs (l+1),h3,QA]⟩
    ·exact(h l).2.2.2.1 ⟨g,by rw[←hqs' l,←hqs (l+1),h3,QA]⟩
   ·have e1:(2*j+1) % 2=1:=by omega
    have e2:(2*j+1) / 2=j:=by omega
    have e3:(2*j+1+1) % 2=0:=by omega
    have e4:(2*j+1+1) / 2 - 1=j:=by omega
    have hod:Odd (2*j+1):=odd_two_mul_add_one _;simp only[e1,e2,e3,e4,if_true,zero_ne_one,if_false];have hE:q j*s j=q' j*s (j+1):=(hqs j).trans (hqs' j).symm;exact⟨hq j,(hsV j).1,⟨fun _ g =>
     ⟨hno (h j).1.1 (h j).2.1.1 (h j).2.2.1 hE.symm (h0 j),hno (h j).2.1.1 (h j).1.1 (h j).2.2.1.symm hE (h0' j)⟩,fun h=>absurd hod (Nat.not_odd_iff_even.2 h)⟩,⟨fun _=>KW hE (h0 j),fun h=>absurd hod (Nat.not_odd_iff_even.2 h)⟩⟩)
 have hφ₀':∀q s q' s',R.N q→ R.Q9 s→ R.N q'→ R.Q9 s'→ q*s=q'*s' → q*s≠0→ V (q*s)→ (d (q*s)≤ m∨¬R.YO T (q*s)) → Df c f q s*(Df c f q' s')⁻¹=φ₀ s*(φ₀ s')⁻¹:=by
  intro q s q' s' hq hs hq' hs' he h0 hv hdm
  have:=hφ₀ ⟨q*s,hv,h0,hdm⟩ s ⟨hs,q,hq,rfl⟩ s' ⟨hs',q',hq',he.symm⟩
  rwa [hδ _ q s hq rfl,hδ _ q' s' hq' he.symm]at this
 obtain⟨κ,hκ⟩:∃κ,∀s,R.Q9 s→ R.First ν s→ φ₀ s=κ:=by
  by_cases h:∃s,R.Q9 s∧R.First ν s
  ·obtain⟨s₀,hs₀,hf₀⟩:=h;refine⟨φ₀ s₀,fun s hs hfs=>VK hTa hd hV hstar ?_ _ ν le_rfl (hνV hf₀.1) hν s s₀
    hs hs₀ hfs hf₀⟩
   intro q s q' s' hq hs hq' hs' he h0 hv hT
   have:=hφ₀' q s q' s' hq hs hq' hs' he h0 hv (Or.inr hT)
   rw[hf q s hq hs.1 h0 hv (Or.inr hT),hf q' s' hq' hs'.1 (he▸h0) (he▸hv) (Or.inr (he▸hT)),mul_inv_cancel]at this;exact mul_inv_eq_one.1 this.symm
  ·exact⟨1,fun s hs hfs=>absurd ⟨s,hs,hfs⟩ h⟩
 refine step (φ:=fun s=>if s∈T then φ₀ s*κ⁻¹ else 1) hd hV hc hstar
  (fun s hs=>if_neg hs) ?_ hf
 intro q s q' s' hq hs hq' hs' he h0 hv hdm hT hl;obtain⟨t,ht,hft⟩:∃t∈T,R.First (q*s) t:=by
  obtain⟨t,ht,e|⟨x,hx,e⟩|⟨y,hy,e⟩|⟨x,y,hx,hy,e⟩⟩:=hT
  ·exact absurd e.symm ((hTa t ht).2 _ _ hq hs.1)
  ·exact⟨t,ht,h0,Or.inr ⟨x,hx,e⟩⟩
  ·have h1:=hstar t y (hTa t ht).1 hy ⟨t,ht,Or.inl rfl⟩ (e▸h0) (e▸hv);exact absurd ((h1 q s hq hs.1 e).symm.trans _ _ _ (h1 q' s' hq' hs'.1 (he▸e))) hl
  ·have h1:=hstar (x*t) y (R.N_mul hx (hTa t ht).1 (QB (e▸h0))) hy
    ⟨t,ht,Or.inr (Or.inl ⟨x,hx,rfl⟩)⟩ (e▸h0) (e▸hv)
   exact absurd ((h1 q s hq hs.1 e).symm.trans _ _ _ (h1 q' s' hq' hs'.1 (he▸e))) hl
 have hφs:∀x,R.Q9 x→ R.First (q*s) x → (if x∈T then φ₀ x*κ⁻¹ else 1)=φ₀ x*κ⁻¹:=by
  intro s₁ hs₁ hf₁
  split_ifs with h
  ·rfl
  ·rw[hκ s₁ hs₁ ((hcomp _ t s₁ hv ht hft hs₁ hf₁).resolve_left h),mul_inv_cancel]
 have f1:R.First (q*s) s:=⟨h0,Or.inr ⟨q,hq,rfl⟩⟩;have f2:R.First (q*s) s':=⟨h0,Or.inr ⟨q',hq',he⟩⟩;rw[hφs s hs f1,hφs s' hs' f2];exact VT (H:=Additive G) (hφ₀' q s q' s' hq hs hq' hs' he h0 hv (Or.inl hdm))
theorem PW {c:S→ S→ G}{f:S→ G}{d:S→ ℕ}{V:S→ Prop}{T:Set S}{ν:S}
  {D:ℕ}(hD:∀μ,d μ < D)(hTa:∀t∈T,R.Q9 t)
  (hd:∀a b,R.N a→ R.N b→ a*b≠0→ d a < d (a*b)∧d b < d (a*b))
  (hV:∀a b,a*b≠0→ V (a*b)→ V a∧V b)
  (hc:∀a b e,R.N a→ R.N b→ R.N e→ a*b*e≠0 → c a b*c (a*b) e=c b e*c a (b*e))
  (hstar:∀q s,R.N q→ R.N s→ R.YO T q→ q*s≠0→ V (q*s)→ ∀a b,R.N a→ R.N b → a*b=q*s→ R.YD (q,s) (a,b))
  (hν:∀t∈T,¬R.First ν t)(hνV:ν≠0→ V ν)
  (hcomp:∀μ t s,V μ→ t∈T→ R.First μ t→ R.Q9 s→ R.First μ s→ s∈T∨R.First ν s)
  (hfin:¬∃ρ:ℕ→ S,∀i ≥ 1,R.N (ρ i)∧V (ρ i)∧Cd i (ρ i) (ρ (i+1)) ∧R.Jn i (ρ i) (ρ (i+1)))
  (hf:∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b)→ ¬R.YO T (a*b)→ Df c f a b=1) :
  ∃f':S→ G,∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b)→ Df c f' a b=1:=by
 have h:∀m:ℕ,∃f':S→ G,∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b) → d (a*b) < m∨¬R.YO T (a*b)→ Df c f' a b=1:=by
  intro m
  induction m with
  | zero=>exact⟨f,fun a b ha hb h0 hv h=>hf a b ha hb h0 hv
    (h.resolve_left (Nat.not_lt_zero _))⟩
  | succ m ih =>
   obtain⟨f',hf'⟩:=ih;exact level hTa hd hV hc hstar hν hνV hcomp hfin hf'
 obtain⟨f',hf'⟩:=h D;exact⟨f',fun a b ha hb h0 hv=>hf' a b ha hb h0 hv (Or.inl (hD _))⟩
theorem LI {d:S→ ℕ}
  (hd:∀a b,R.N a→ R.N b→ a*b≠0→ d a < d (a*b)∧d b < d (a*b)) :
  ∀(k:ℕ) (a b:S),d a≤ k→ R.N a→ R.N b→ a*b≠0 → ∃s q,R.Q9 s∧R.N q∧s*q=a*b∧R.YD (a,b) (s,q):=by
 intro k
 induction k with
 | zero =>
  intro a b hk ha hb h0;refine⟨a,b,⟨ha,fun x y hx hy h=>?_⟩,hb,rfl,Relation.EqvGen.refl _⟩
  have:=(hd x y hx hy (h▸QB h0)).1
  rw[←h]at this;omega
 | succ k ih =>
  intro a b hk ha hb h0;by_cases h:R.Q9 a
  ·exact⟨a,b,h,hb,rfl,Relation.EqvGen.refl _⟩
  simp only[Q9,ha,true_and,not_forall,not_not]at h;obtain⟨x,y,hx,hy,rfl⟩:=h;have h1:=(hd x y hx hy (QB h0)).1;have h2:x*(y*b)≠0:=by rwa [←QA]
  have hN:=R.N_mul hy hb (QC h2);obtain⟨s,q,hs,hq,e,l⟩:=ih x (y*b) (by omega) hx hN h2
  exact⟨s,q,hs,hq,by rw[e,QA],(R.JE hx hy hb).symm.trans _ _ _ l⟩
theorem VL {d:S→ ℕ}{V:S→ Prop}{T:Set S}
  (hd:∀a b,R.N a→ R.N b→ a*b≠0→ d a < d (a*b)∧d b < d (a*b))
  (hV:∀a b,a*b≠0→ V (a*b)→ V a∧V b)
  (hT:∀t∈T,R.Q9 t∧∃(n:ℕ)(ρ:ℕ→ S),Odd n∧ρ n=t ∧(∀i,1≤ i→ i≤ n→ R.N (ρ i))∧(∀i,1≤ i→ i < n→ Cd i (ρ i) (ρ (i+1))) ∧∀j,1≤ j→ j≤ n→ ∀r w,R.Q9 w→ V r→ V w→ R.Jn j r w → ((Odd j∧∃q,R.N q∧r=q*ρ j)∨(Even j∧∃p,R.N p∧r=ρ j*p)∨j=n∧r=ρ n) → (1 < j→ Cd (j - 1) (ρ (j - 1)) r)→ Cd j r w→ False) :
  ∀q s,R.N q→ R.N s→ R.YO T q→ q*s≠0→ V (q*s)→ ∀a b,R.N a→ R.N b → a*b=q*s→ R.YD (q,s) (a,b):=by
 intro q s hq hs hqT h0 hv a b ha hb he;have main:∀t∈T,∀x y,R.N y→ x*t*y=q*s→ R.YD (x*t,y) (a,b):=by
  intro t ht x y hy hxy;obtain⟨-,n,ρ,hn,rfl,h1,h2,h3⟩:=hT t ht;obtain⟨w'',w₁,hw'',hw₁,e₁,l₁⟩:=K4 hd ha hb (he▸h0);obtain⟨w₂,w',hw₂,hw',e₂,l₂⟩:=LI hd _ a b le_rfl ha hb (he▸h0);exact((R.key hV h1 h2 h3 h0 hv hw₁ hw₂ (e₂.trans he) (e₁.trans he)
   (l₁.symm.trans _ _ _ l₂) n hn.pos le_rfl).1 hn x y hy
    (fun h=>absurd h (lt_irrefl n)) hxy).trans _ _ _ l₂.symm
 obtain⟨t,ht,rfl|⟨x,hx,rfl⟩|⟨y,hy,rfl⟩|⟨x,y,hx,hy,rfl⟩⟩:=hqT
 ·obtain⟨e,-,he'⟩:=R.Y9 (QB h0);simpa only[he']using main q ht e s hs (by rw[he'])
 ·exact main t ht x s hs rfl
 ·have h4:t*(y*s)≠0:=by rwa [←QA]
  obtain⟨e,-,he'⟩:=R.Y9 (QB h4);have h5:=main t ht e (y*s) (R.N_mul hy hs (QC h4))
   (by rw[he',←QA])
  rw[he']at h5;exact(R.JE (hT t ht).1.1 hy hs).symm.trans _ _ _ h5
 ·have h4:x*t*(y*s)≠0:=by rwa [←QA]
  exact(R.JE (R.N_mul hx (hT t ht).1.1 (QB h4)) hy hs).symm.trans
   _ _ _ (main t ht x (y*s) (R.N_mul hy hs (QC h4)) (by rw[←QA]))
variable (R) in
def Tk (V:S→ Prop)(n:ℕ)(ρ:ℕ→ S):Prop :=1≤ n∧(∀i,1≤ i→ i≤ n→ R.N (ρ i)∧V (ρ i)) ∧(∀i,1≤ i→ i < n→ Cd i (ρ i) (ρ (i+1))∧R.Jn i (ρ i) (ρ (i+1)))∧R.Q9 (ρ n)
theorem VC {d:S→ ℕ}{V:S→ Prop}{D:ℕ}(hD:∀μ,d μ < D){s:S}
  (hs:R.Q9 s)(hsV:V s)
  (hbd:∃L,∀n ρ,R.Tk V n ρ→ n≤ L) :
  ∃n ρ,R.Tk V n ρ∧∀i,1≤ i→ i≤ n→ ∀n' ρ',R.Tk V n' ρ'→ i≤ n' → (∀k,1≤ k→ k < i→ d (ρ' k)=d (ρ k))→ d (ρ' i)≤ d (ρ i)∧(i=n→ d (ρ' n)=d (ρ n)→ n'=n):=by
 classical
 let Ext:ℕ→ (ℕ→ S)→ Prop:=fun j ρ =>
  ∃n ρ',R.Tk V n ρ'∧j < n∧∀k,1≤ k→ k≤ j→ d (ρ' k)=d (ρ k)
 have hstep:∀j ρ,∃ρ₁,Ext j ρ→ (∀k,1≤ k→ k≤ j→ d (ρ₁ k)=d (ρ k)) ∧(∃n,j < n∧R.Tk V n ρ₁)∧∀n' ρ',R.Tk V n' ρ'→ j < n' → (∀k,1≤ k→ k≤ j→ d (ρ' k)=d (ρ k))→ d (ρ' (j+1))≤ d (ρ₁ (j+1)):=by
  intro j ρ;by_cases h:Ext j ρ
  ·let A:Set (ℕ→ S):={ρ'|(∃n,j < n∧R.Tk V n ρ')∧∀k,1≤ k→ k≤ j→ d (ρ' k)=d (ρ k)};have hA:A.Nonempty:=by
    obtain⟨n,ρ',h1,h2,h3⟩:=h;exact⟨ρ',⟨n,h2,h1⟩,h3⟩
   obtain⟨ρ₁,h1,h2⟩:=WellFounded.has_min
    (measure fun ρ':ℕ→ S=>D - d (ρ' (j+1))).wf A hA
   refine⟨ρ₁,fun _=>⟨h1.2,h1.1,fun n' ρ' h3 h4 h5=>?_⟩⟩;have h6:¬(D - d (ρ' (j+1)) < D - d (ρ₁ (j+1))):=h2 ρ' ⟨⟨n',h4,h3⟩,h5⟩;have h7:=hD (ρ' (j+1));omega
  ·exact⟨ρ,fun h'=>absurd h' h⟩
 choose g hg using hstep;let σ:ℕ→ ℕ→ S:=fun j=>Nat.rec (fun _=>s) (fun j ρ=>g j ρ) j;have hσ:∀j,σ (j+1)=g j (σ j):=fun _=>rfl;have hagree:∀j,(∀i < j,Ext i (σ i))→ ∀i≤ j,∀k,1≤ k→ k≤ i→ d (σ j k)=d (σ i k):=by
  intro j
  induction j with
  | zero=>intro _ i hi k h1 h2;omega
  | succ j ih =>
   intro hE i hi k h1 h2;rcases Nat.lt_or_ge j i with h|h
   ·rw[show i=j+1 by omega]
   ·rw[hσ,(hg j (σ j) (hE j (by omega))).1 k h1 (by omega)]
    exact ih (fun i hi=>hE i (by omega)) i h k h1 h2
 rcases Classical.em (∀j:ℕ,Ext j (σ j))with hall|hall
 ·obtain⟨L,hL⟩:=hbd;obtain⟨n,ρ',h1,h2,-⟩:=hall L;exact absurd (hL n ρ' h1) (by omega)
 ·push Not at hall;obtain⟨j,hj,hmin'⟩:=WellFounded.has_min (measure (id:ℕ→ ℕ)).wf
   {j:ℕ|¬Ext j (σ j)} hall
  have hmin:∀i < j,Ext i (σ i):=fun i hi=>by
   by_contra h;exact hmin' i h hi
  obtain _|l:=j
  ·exact absurd ⟨1,fun _=>s,⟨le_rfl,fun _ _ _=>⟨hs.1,hsV⟩,fun i h1 h2=>by omega,hs⟩,one_pos,fun k h1 h2=>by omega⟩ hj
  obtain⟨n,hn,htk⟩:=(hg l (σ l) (hmin l (by omega))).2.1
  rw[←hσ]at htk;have hnl:n=l+1:=by
   by_contra hne;exact hj ⟨n,_,htk,by omega,fun _ _ _=>rfl⟩
  subst hnl;refine⟨l+1,σ (l+1),htk,fun i h1 h2 n' ρ' h3 h4 h5=>⟨?_,fun he h6=>?_⟩⟩
  ·obtain⟨i,rfl⟩:∃k,i=k+1:=⟨i - 1,by omega⟩
   rw[hagree (l+1) hmin (i+1) h2 (i+1) (by omega) le_rfl,hσ]
   refine(hg i (σ i) (hmin i (by omega))).2.2 n' ρ' h3 (by omega) fun k hk1 hk2=>?_
   rw[h5 k hk1 (by omega)]
   exact hagree (l+1) hmin i (by omega) k hk1 hk2
  ·subst he;by_contra hne;refine hj ⟨n',ρ',h3,by omega,fun k hk1 hk2=>?_⟩
   rcases Nat.lt_or_ge k (l+1)with h|h
   ·exact h5 k hk1 h
   ·rw[show k=l+1 by omega,h6]
end Rescale
end Ray
structure LC (K:Type){A:Type} [Field K] [Ring A] [Algebra K A]{n:ℕ}(e:Fin n→ A)
  (b:Fin n→ Fin n→ A):Prop where
 ne:∀i,e i≠0
 idem:∀i,e i*e i=e i
 orth:∀i j,i≠j→ e i*e j=0
 sum:∑ i,e i=1
 diag:∀i,b i i=e i
 mem:∀j i,e j*b j i*e i=b j i
 gen:∀j i x,∃c:K,e j*x*e i=c•b j i
 nil:∀i j,i≠j→ b i j*b j i=0
abbrev W_I {A:Type} [Ring A] {n:ℕ} (b:Fin n→ Fin n→ A):Type :=
 {p:Fin n × Fin n // b p.1 p.2≠0}
section
variable {K A:Type} [Field K][Ring A][Algebra K A]{n:ℕ}{e:Fin n→ A}
 {b:Fin n→ Fin n→ A}
noncomputable def UU (b:Fin n→ Fin n→ A)(j i:Fin n):Option (W_I b) :=open Classical in if h:b j i≠0 then some ⟨(j,i),h⟩ else none
noncomputable def KO (b:Fin n→ Fin n→ A) :
  Option (W_I b)→ Option (W_I b)→ Option (W_I b)
 | none,_=>none
 | some _,none=>none
 | some p,some q=>open Classical in
   if b p.1.1 p.1.2*b q.1.1 q.1.2=0 then none else UU b p.1.1 q.1.2
theorem V9 {j i:Fin n}(h:b j i≠0):UU b j i=some ⟨(j,i),h⟩:=dif_pos h
theorem LX (s:Option (W_I b)):KO b s none=none:=by
 rcases s with _|s <;> rfl
theorem KX {p q:W_I b}(h:b p.1.1 p.1.2*b q.1.1 q.1.2=0) :
  KO b (some p) (some q)=none:=if_pos h
theorem W_l (h:LC K e b)(j i:Fin n):e j*b j i=b j i:=by
 rw[←h.mem j i,QA (e j),←QA (e j) (e j),h.idem]
theorem W_r (h:LC K e b)(j i:Fin n):b j i*e i=b j i:=by
 rw[←h.mem j i,QA _ (e i) (e i),h.idem]
theorem LN (h:LC K e b)(p q:W_I b)(h0:b p.1.1 p.1.2*b q.1.1 q.1.2≠0) :
  ∃hne:b p.1.1 q.1.2≠0,KO b (some p) (some q)=some ⟨(p.1.1,q.1.2),hne⟩ ∧p.1.2=q.1.1∧∃c:K,c≠0∧b p.1.1 p.1.2*b q.1.1 q.1.2=c•b p.1.1 q.1.2:=by
 have h1:p.1.2=q.1.1:=by
  by_contra h1;apply h0;rw[←W_r h p.1.1 p.1.2,←W_l h q.1.1 q.1.2,QA,←QA (e p.1.2),h.orth _ _ h1,zero_mul,mul_zero]
 obtain⟨c,hc⟩:=h.gen p.1.1 q.1.2 (b p.1.1 p.1.2*b q.1.1 q.1.2);rw[←QA,W_l h,QA,W_r h]at hc;have hne:b p.1.1 q.1.2≠0:=fun h2=>h0 (by rw[hc,h2,smul_zero])
 refine⟨hne,(if_neg h0).trans (V9 hne),h1,c,fun h2=>h0 ?_,hc⟩;rw[hc,h2,zero_smul]
theorem WN (h:LC K e b)(s t u:Option (W_I b)) :
  KO b (KO b s t) u=KO b s (KO b t u):=by
 rcases s with _|p
 ·rfl
 rcases t with _|q
 ·rfl
 rcases u with _|r
 ·rw[LX,LX,LX]
 by_cases h1:b p.1.1 p.1.2*b q.1.1 q.1.2=0
 ·rw[KX h1];by_cases h2:b q.1.1 q.1.2*b r.1.1 r.1.2=0
  ·rw[KX h2];rfl
  ·obtain⟨hne,e1,-,c,hc0,hc⟩:=LN h q r h2;rw[e1];have h3:c•(b p.1.1 p.1.2*b q.1.1 r.1.2)=0:=by rw[←QG,←hc,←QA,h1,zero_mul]
   exact(KX (p:=p) (q:=⟨(q.1.1,r.1.2),hne⟩)
    ((smul_eq_zero.mp h3).resolve_left hc0)).symm
 ·obtain⟨hne1,e1,-,c,hc0,hc⟩:=LN h p q h1;rw[e1];by_cases h2:b q.1.1 q.1.2*b r.1.1 r.1.2=0
  ·rw[KX h2];have h3:c•(b p.1.1 q.1.2*b r.1.1 r.1.2)=0:=by rw[←QF,←hc,QA,h2,mul_zero]
   exact KX (p:=⟨(p.1.1,q.1.2),hne1⟩) (q:=r)
    ((smul_eq_zero.mp h3).resolve_left hc0)
  ·obtain⟨hne2,e3,-,d,hd0,hd⟩:=LN h q r h2;rw[e3];have key:c•(b p.1.1 q.1.2*b r.1.1 r.1.2)=d•(b p.1.1 p.1.2*b q.1.1 r.1.2):=by rw[←QF,←hc,←QG,←hd,QA]
   by_cases h3:b p.1.1 q.1.2*b r.1.1 r.1.2=0
   ·rw[h3,smul_zero]at key;exact(KX (p:=⟨(p.1.1,q.1.2),hne1⟩) (q:=r) h3).trans
     (KX (p:=p) (q:=⟨(q.1.1,r.1.2),hne2⟩)
      ((smul_eq_zero.mp key.symm).resolve_left hd0)).symm
   ·have h4:b p.1.1 p.1.2*b q.1.1 r.1.2≠0:=by
     intro h4;rw[h4,smul_zero]at key;exact h3 ((smul_eq_zero.mp key).resolve_left hc0)
    obtain⟨_,e5,-⟩:=LN h ⟨(p.1.1,q.1.2),hne1⟩ r h3;obtain⟨_,e6,-⟩:=LN h p ⟨(q.1.1,r.1.2),hne2⟩ h4;exact e5.trans e6.symm
def W_S (_:LC K e b):Type:=Option (W_I b)
noncomputable instance W_sg (h:LC K e b):SemigroupWithZero (W_S h) where
 mul:=KO b
 mul_assoc:=WN h
 zero:=(none:Option (W_I b))
 zero_mul:=fun _=>rfl
 mul_zero:=LX
end
section
variable {K A:Type} [Field K][Ring A][Algebra K A]{n:ℕ}{e:Fin n→ A}
 {b:Fin n→ Fin n→ A}
end
namespace Ray
variable {S:Type} [SemigroupWithZero S](R:Ray S)
section Rescale
variable {G:Type} [CommGroup G]
variable {R}
variable (R) in
def JW (V:S→ Prop)(n:ℕ)(ρ:ℕ→ S):Set S :=
 {t|∃τ:ℕ→ S,(∀k < n,τ k=ρ k)∧τ n=t∧R.Tk V n τ}
theorem P5 {V:S→ Prop}{m:ℕ}{ρ:ℕ→ S}(h:R.Tk V (m+1) ρ){s:S}
  (hs:R.Q9 s)(hsV:V s)(hl:1≤ m→ Cd m (ρ m) s∧R.Jn m (ρ m) s) :
  s∈R.JW V (m+1) ρ:=by
 obtain⟨τ,t1,t2⟩:∃τ:ℕ→ S,(∀k < m+1,τ k=ρ k)∧τ (m+1)=s :=⟨fun k=>if k < m+1 then ρ k else s,fun k hk=>if_pos hk,if_neg (lt_irrefl _)⟩
 refine⟨τ,t1,t2,⟨by omega,fun i h1 h2=>?_,fun i h1 h2=>?_,by rw[t2];exact hs⟩⟩
 ·rcases Nat.lt_or_ge i (m+1)with h3|h3
  ·rw[t1 i h3];exact h.2.1 i h1 h2
  ·rw[show i=m+1 by omega,t2];exact⟨hs.1,hsV⟩
 ·rcases Nat.lt_or_ge (i+1) (m+1)with h3|h3
  ·rw[t1 i h2,t1 (i+1) h3];exact h.2.2.1 i h1 h2
  ·rw[show i=m by omega,t1 m (Nat.lt_succ_self m),t2];exact hl (by omega)
theorem PX {d:S→ ℕ}{V:S→ Prop}
  (hd:∀a b,R.N a→ R.N b→ a*b≠0→ d a < d (a*b)∧d b < d (a*b))
  (hV0:¬V 0)(ha0:∀s,R.Q9 s→ d s=0){n:ℕ}{ρ τ:ℕ→ S}
  (hmax:∀i,1≤ i→ i≤ n→ ∀n' ρ',R.Tk V n' ρ'→ i≤ n' → (∀k,1≤ k→ k < i→ d (ρ' k)=d (ρ k)) → d (ρ' i)≤ d (ρ i)∧(i=n→ d (ρ' n)=d (ρ n)→ n'=n))
  (hρ:R.Q9 (ρ n))(hlt:∀k < n,τ k=ρ k)(ht:R.Tk V n τ) :
  ∀j,1≤ j→ j≤ n→ ∀r w,R.Q9 w→ V r→ V w→ R.Jn j r w → ((Odd j∧∃q,R.N q∧r=q*τ j)∨(Even j∧∃p,R.N p∧r=τ j*p)∨j=n∧r=τ n) → (1 < j→ Cd (j - 1) (τ (j - 1)) r)→ Cd j r w→ False:=by
 intro j hj hjn r w hw hr hwV hJ hform hC hC';have hdτ:d (τ j)=d (ρ j):=by
  rcases Nat.lt_or_ge j n with h|h
  ·rw[hlt j h]
  ·rw[show j=n by omega,ha0 _ hρ,ha0 _ ht.2.2.2]
 have hr0:r≠0:=fun h=>hV0 (h▸hr);have hNτ:R.N (τ j):=(ht.2.1 j hj hjn).1;have hNr:R.N r:=by
  rcases hform with⟨-,q,hq,e⟩|⟨-,p,hp,e⟩|⟨-,e⟩
  ·rw[e];exact R.N_mul hq hNτ (by rw[←e];exact hr0)
  ·rw[e];exact R.N_mul hNτ hp (by rw[←e];exact hr0)
  ·rw[e];exact(ht.2.1 n ht.1 le_rfl).1
 have hJ':∀k,k+1=j→ 1≤ k→ R.Jn k (τ k) r:=by
  intro k hk hk1;subst hk;have h1:=(ht.2.2.1 k hk1 (by omega)).2
  rcases hform with⟨ho,q,hq,e⟩|⟨he,p,hp,e⟩|⟨h2,e⟩
  ·refine⟨fun h=>absurd ho (Nat.not_odd_iff_even.2 h.add_one),fun h=>?_⟩;obtain⟨x,hx,h3,h4⟩:=h1.2 h;exact⟨x,hx,h3,by rw[e,QA,h4]⟩
  ·refine⟨fun h=>?_,fun h=>absurd he (Nat.not_even_iff_odd.2 h.add_one)⟩;obtain⟨x,hx,h3,h4⟩:=h1.1 h;exact⟨x,hx,h3,by rw[e,←QA,h4]⟩
  ·rw[e,←h2];exact h1
 obtain⟨σ,s1,s2,s3⟩:∃σ:ℕ→ S,(∀k < j,σ k=τ k)∧σ j=r∧σ (j+1)=w:=by
  refine⟨fun k=>if k < j then τ k else if k=j then r else w,fun k hk=>if_pos hk,?_,?_⟩
  ·dsimp only
   rw[if_neg (lt_irrefl j),if_pos rfl]
  ·dsimp only
   rw[if_neg (by omega),if_neg (by omega)]
 have htk:R.Tk V (j+1) σ:=by
  refine⟨by omega,fun k h1 h2=>?_,fun k h1 h2=>?_,by rw[s3];exact hw⟩
  ·rcases Nat.lt_trichotomy k j with h|h|h
   ·rw[s1 k h];exact ht.2.1 k h1 (by omega)
   ·rw[h,s2];exact⟨hNr,hr⟩
   ·rw[show k=j+1 by omega,s3];exact⟨hw.1,hwV⟩
  ·rcases Nat.lt_trichotomy (k+1) j with h|h|h
   ·rw[s1 k (by omega),s1 (k+1) h];exact ht.2.2.1 k h1 (by omega)
   ·rw[s1 k (by omega),h,s2]
    have h3:=hC (by omega)
    rw[show j - 1=k by omega]at h3
    exact⟨h3,hJ' k h h1⟩
   ·rw[show k=j by omega,s2,s3];exact⟨hC',hJ⟩
 have h1:=hmax j hj hjn (j+1) σ htk (by omega) fun k hk1 hk2=>by rw[s1 k hk2,hlt k (by omega)]
 rcases hform with⟨-,q,hq,e⟩|⟨-,p,hp,e⟩|⟨h2,e⟩
 ·have h3:=(hd q (τ j) hq hNτ (by rw[←e];exact hr0)).2
  rw[←e,hdτ,←s2]at h3;exact absurd h1.1 (Nat.not_le.2 h3)
 ·have h3:=(hd (τ j) p hNτ hp (by rw[←e];exact hr0)).1
  rw[←e,hdτ,←s2]at h3;exact absurd h1.1 (Nat.not_le.2 h3)
 ·have h5:d (σ n)=d (ρ n):=by
   have h6:σ n=τ j:=by rw[←h2,s2,e,h2]
   rw[h6,hdτ,h2]
  have h4:=h1.2 h2 h5;omega
theorem VU {d:S→ ℕ}{V:S→ Prop}{T:Set S}
  (hd:∀a b,R.N a→ R.N b→ a*b≠0→ d a < d (a*b)∧d b < d (a*b))
  (hV:∀a b,a*b≠0→ V (a*b)→ V a∧V b)
  (hT:∀t∈T,R.Q9 t∧∃(n:ℕ)(ρ:ℕ→ S),Even n∧1≤ n∧ρ n=t ∧(∀i,1≤ i→ i≤ n→ R.N (ρ i))∧(∀i,1≤ i→ i < n→ Cd i (ρ i) (ρ (i+1))) ∧∀j,1≤ j→ j≤ n→ ∀r w,R.Q9 w→ V r→ V w→ R.Jn j r w → ((Odd j∧∃q,R.N q∧r=q*ρ j)∨(Even j∧∃p,R.N p∧r=ρ j*p)∨j=n∧r=ρ n) → (1 < j→ Cd (j - 1) (ρ (j - 1)) r)→ Cd j r w→ False) :
  ∀q s,R.N q→ R.N s→ R.YO T s→ q*s≠0→ V (q*s)→ ∀a b,R.N a→ R.N b → a*b=q*s→ R.YD (q,s) (a,b):=by
 intro q s hq hs hsT h0 hv a b ha hb he;have main:∀t∈T,∀x y,R.N x→ x*(t*y)=q*s→ R.YD (x,t*y) (a,b):=by
  intro t ht x y hx hxy;obtain⟨-,n,ρ,hn,hn1,rfl,h1,h2,h3⟩:=hT t ht;obtain⟨w'',w₁,hw'',hw₁,e₁,l₁⟩:=K4 hd ha hb (he▸h0);obtain⟨w₂,w',hw₂,hw',e₂,l₂⟩:=LI hd _ a b le_rfl ha hb (he▸h0);exact((R.key hV h1 h2 h3 h0 hv hw₁ hw₂ (e₂.trans he) (e₁.trans he)
   (l₁.symm.trans _ _ _ l₂) n hn1 le_rfl).2 hn x y hx
    (fun h=>absurd h (lt_irrefl n)) hxy).trans _ _ _ l₂.symm
 obtain⟨t,ht,e|⟨x,hx,e⟩|⟨y,hy,e⟩|⟨x,y,hx,hy,e⟩⟩:=hsT
 ·obtain⟨z,-,hz⟩:=R.Y3 (QC h0);have h5:=main s (e▸ht) q z hq (by rw[hz])
  rwa [hz]at h5
 ·have h4:q*x*t≠0:=by rw[QA,←e];exact h0
  obtain⟨z,-,hz⟩:=R.Y3 (QC h4);have h5:=main t ht (q*x) z (R.N_mul hq hx (QB h4))
   (by rw[hz,QA,←e])
  rw[hz]at h5;rw[e];exact(R.JE hq hx (hT t ht).1.1).trans _ _ _ h5
 ·rw[e];exact main t ht q y hq (by rw[←e])
 ·rw[QA]at e;have h4:q*x*(t*y)≠0:=by rw[QA,←e];exact h0
  have h5:=main t ht (q*x) y (R.N_mul hq hx (QB h4))
   (by rw[QA,←e])
  rw[e];exact(R.JE hq hx (R.N_mul (hT t ht).1.1 hy (QC h4))).trans _ _ _ h5
theorem WA {c:S→ S→ G}{f:S→ G}{d:S→ ℕ}{V:S→ Prop}{D:ℕ}
  (hD:∀μ,d μ < D)
  (hd:∀a b,R.N a→ R.N b→ a*b≠0→ d a < d (a*b)∧d b < d (a*b))
  (ha0:∀s,R.Q9 s→ d s=0)
  (hV:∀a b,a*b≠0→ V (a*b)→ V a∧V b)(hV0:¬V 0)
  (hc:∀a b e,R.N a→ R.N b→ R.N e→ a*b*e≠0 → c a b*c (a*b) e=c b e*c a (b*e))
  (hfin:¬∃ρ:ℕ→ S,∀i ≥ 1,R.N (ρ i)∧V (ρ i)∧Cd i (ρ i) (ρ (i+1)) ∧R.Jn i (ρ i) (ρ (i+1)))
  {m:ℕ}{ρ:ℕ→ S}(hm:Even m)(htk:R.Tk V (m+1) ρ)
  (hmax:∀i,1≤ i→ i≤ m+1→ ∀n' ρ',R.Tk V n' ρ'→ i≤ n' → (∀k,1≤ k→ k < i→ d (ρ' k)=d (ρ k)) → d (ρ' i)≤ d (ρ i)∧(i=m+1→ d (ρ' (m+1))=d (ρ (m+1))→ n'=m+1))
  (hf:∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b) → ¬R.YO (R.JW V (m+1) ρ) (a*b)→ Df c f a b=1) :
  ∃f':S→ G,∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b)→ Df c f' a b=1:=by
 refine PW (T:=R.JW V (m+1) ρ) (ν:=if m=0 then 0 else ρ m) hD ?_ hd hV hc
  (VL hd hV ?_) ?_ ?_ ?_ hfin hf
 ·rintro t ⟨τ,-,rfl,h⟩;exact h.2.2.2
 ·rintro t ⟨τ,h1,rfl,h⟩;exact⟨h.2.2.2,m+1,τ,hm.add_one,rfl,fun i h2 h3=>(h.2.1 i h2 h3).1,fun i h2 h3=>(h.2.2.1 i h2 h3).1,PX hd hV0 ha0 hmax htk.2.2.2 h1 h⟩
 ·rintro t ⟨τ,h1,rfl,h⟩ hF;rcases Nat.eq_zero_or_pos m with h0|h0
  ·rw[if_pos h0]at hF;exact hF.1 rfl
  ·rw[if_neg h0.ne']at hF;have h2:=(h.2.2.1 m h0 (Nat.lt_succ_self m)).1.2 hm;rw[h1 m (Nat.lt_succ_self m)]at h2;obtain⟨hne,e|⟨g,-,e⟩⟩:=hF
   ·obtain⟨x,-,hx⟩:=R.Y9 (a:=τ (m+1)) (by rw[←e];exact hne)
    exact(h2 x).1 (e.trans hx.symm)
   ·exact(h2 g).1 e
 ·intro h;rcases Nat.eq_zero_or_pos m with h0|h0
  ·rw[if_pos h0]at h;exact absurd rfl h
  ·rw[if_neg h0.ne'];exact(htk.2.1 m h0 (Nat.le_succ m)).2
 ·rintro μ t s hμ ⟨τ,h1,rfl,h⟩ ⟨hμ0,hFt⟩ hs ⟨-,hFs⟩;have hsV:V s:=by
   rcases hFs with e|⟨g,-,e⟩
   ·rw[←e];exact hμ
   ·exact(hV g s (by rw[←e];exact hμ0) (by rw[←e];exact hμ)).2
  by_cases hF:R.First (if m=0 then 0 else ρ m) s
  ·exact Or.inr hF
  refine Or.inl (P5 htk hs hsV fun hm1=>?_);rw[if_neg (by omega)]at hF
  have h2:=(h.2.2.1 m hm1 (Nat.lt_succ_self m)).2;rw[h1 m (Nat.lt_succ_self m)]at h2;obtain⟨x,hx,hx1,hx2⟩:=h2.2 hm;have hN:=htk.2.1 m hm1 (Nat.le_succ m);have hν0:ρ m≠0:=fun h0=>hV0 (h0▸hN.2);have hs0:s≠0:=fun h0=>hV0 (h0▸hsV);have hμx:μ*x=μ:=by
   rcases hFt with e|⟨g,-,e⟩
   ·rw[e,hx2]
   ·rw[e,QA,hx2]
  have hsx:s*x=s:=by
   rcases hFs with e|⟨g,-,e⟩
   ·rw[←e];exact hμx
   ·have h3:g*(s*x)=μ:=by rw[←QA,←e,hμx]
    exact R.YH (h3.trans e) (by rw[h3];exact hμ0)
  refine⟨⟨fun ho=>absurd hm (Nat.not_even_iff_odd.2 ho),fun _ g=>⟨fun e=>?_,fun e=>?_⟩⟩,⟨fun ho=>absurd hm (Nat.not_even_iff_odd.2 ho),fun _=>⟨x,hx,hx1,hsx⟩⟩⟩
  ·by_cases hg:R.N g
   ·exact hF ⟨hν0,Or.inr ⟨g,hg,e⟩⟩
   ·exact hF ⟨hν0,Or.inl (e.trans (R.id_mul hg (by rw[←e];exact hν0)))⟩
  ·by_cases hg:R.N g
   ·exact hs.2 g (ρ m) hg hN.1 e
   ·exact hF ⟨hν0,Or.inl (e.trans (R.id_mul hg (by rw[←e];exact hs0))).symm⟩
theorem Y2 {a:Sᵐᵒᵖ}(h:a≠0):a.unop≠0:=fun h'=>h (QE h')
variable (R) in
def op:Ray Sᵐᵒᵖ where
 N a:=R.N a.unop
 N_mul:=by
  intro a b ha hb h;exact R.N_mul (a:=b.unop) (b:=a.unop) hb ha (Y2 h)
 id_mul:=by
  intro g b hg h;have h1:b.unop*g.unop=b.unop:=R.mul_id hg (Y2 h);exact QE h1
 mul_id:=by
  intro g b hg h;have h1:g.unop*b.unop=b.unop:=R.id_mul hg (Y2 h);exact QE h1
 Y9:=by
  intro a ha;obtain⟨e,he,h⟩:=R.Y3 (Y2 ha);exact⟨QX e,he,QE h⟩
 Y3:=by
  intro a ha;obtain⟨e,he,h⟩:=R.Y9 (Y2 ha);exact⟨QX e,he,QE h⟩
 YH:=by
  intro a b c h h0;have h1:b.unop*a.unop=c.unop*a.unop:=congrArg QY h;exact QE (R.YE h1 (Y2 h0))
 YE:=by
  intro a b c h h0;have h1:c.unop*a.unop=c.unop*b.unop:=congrArg QY h;exact QE (R.YH h1 (Y2 h0))
theorem TF {p q:S × S}(h:R.YD p q):R.op.YD
  (QX p.2,QX p.1) (QX q.2,QX q.1):=by
 induction h with
 | rel p q h =>
  obtain⟨a,b,c,ha,hb,hc,rfl,rfl⟩:=h;exact(R.op.JE (a:=QX c) (b:=QX b)
   (c:=QX a) hc hb ha).symm
 | refl p=>exact Relation.EqvGen.refl _
 | symm p q _ ih=>exact ih.symm
 | trans p q r _ _ ih₁ ih₂=>exact ih₁.trans _ _ _ ih₂
theorem TG {T:Set S}{μ:Sᵐᵒᵖ} :
  R.op.YO {t|t.unop∈T} μ↔R.YO T μ.unop:=by
 constructor
 ·rintro⟨t,ht,e|⟨a,ha,e⟩|⟨b,hb,e⟩|⟨a,b,ha,hb,e⟩⟩
  ·exact⟨t.unop,ht,Or.inl (congrArg QY e)⟩
  ·exact⟨t.unop,ht,Or.inr (Or.inr (Or.inl ⟨a.unop,ha,congrArg QY e⟩))⟩
  ·exact⟨t.unop,ht,Or.inr (Or.inl ⟨b.unop,hb,congrArg QY e⟩)⟩
  ·have h1:μ.unop=b.unop*(t.unop*a.unop):=congrArg QY e;exact⟨t.unop,ht,Or.inr (Or.inr (Or.inr ⟨b.unop,a.unop,hb,ha,h1.trans (QA _ _ _).symm⟩))⟩
 ·rintro⟨t,ht,e|⟨a,ha,e⟩|⟨b,hb,e⟩|⟨a,b,ha,hb,e⟩⟩
  ·exact⟨QX t,ht,Or.inl (QE e)⟩
  ·exact⟨QX t,ht,Or.inr (Or.inr (Or.inl ⟨QX a,ha,QE e⟩))⟩
  ·exact⟨QX t,ht,Or.inr (Or.inl ⟨QX b,hb,QE e⟩)⟩
  ·have h1:μ.unop=a*(t*b):=e.trans (QA _ _ _);exact⟨QX t,ht,Or.inr (Or.inr (Or.inr ⟨QX b,QX a,hb,ha,QE h1⟩))⟩
theorem UG (c:S→ S→ G)(f:S→ G)(a b:Sᵐᵒᵖ) :
  Df (fun a b:Sᵐᵒᵖ=>c b.unop a.unop) (fun a=>f a.unop) a b=Df c f b.unop a.unop :=congrArg (fun x=>x*f (b.unop*a.unop)) (mul_right_comm (c b.unop a.unop) _ _)
theorem VV {V:S→ Prop}(hV:∀a b,a*b≠0→ V (a*b)→ V a∧V b)(hV0:¬V 0)
  {m:ℕ}{ρ:ℕ→ S}(hm:Odd m)(htk:R.Tk V (m+1) ρ){μ t s:S}(hμ:V μ)
  (ht:t∈R.JW V (m+1) ρ)(hμ0:μ≠0)(hFt:μ=t∨∃g,R.N g∧μ=t*g)
  (hs:R.Q9 s)(hFs:μ=s∨∃g,R.N g∧μ=s*g)
  (hF:¬(ρ m=s∨∃g,R.N g∧ρ m=s*g)):s∈R.JW V (m+1) ρ:=by
 obtain⟨τ,h1,rfl,h⟩:=ht;have hsV:V s:=by
  rcases hFs with e|⟨g,-,e⟩
  ·rw[←e];exact hμ
  ·exact(hV s g (by rw[←e];exact hμ0) (by rw[←e];exact hμ)).1
 refine P5 htk hs hsV fun hm1=>?_;have h2:=(h.2.2.1 m hm1 (Nat.lt_succ_self m)).2;rw[h1 m (Nat.lt_succ_self m)]at h2;obtain⟨x,hx,hx1,hx2⟩:=h2.1 hm;have hN:=htk.2.1 m hm1 (Nat.le_succ m);have hν0:ρ m≠0:=fun h0=>hV0 (h0▸hN.2);have hs0:s≠0:=fun h0=>hV0 (h0▸hsV);have hμx:x*μ=μ:=by
  rcases hFt with e|⟨g,-,e⟩
  ·rw[e,hx2]
  ·rw[e,←QA,hx2]
 have hsx:x*s=s:=by
  rcases hFs with e|⟨g,-,e⟩
  ·rw[←e];exact hμx
  ·have h3:x*s*g=μ:=by rw[QA,←e,hμx]
   exact R.YE (h3.trans e) (by rw[h3];exact hμ0)
 refine⟨⟨fun _ g=>⟨fun e=>?_,fun e=>?_⟩,fun he=>absurd hm (Nat.not_odd_iff_even.2 he)⟩,⟨fun _=>⟨x,hx,hx1,hsx⟩,fun he=>absurd hm (Nat.not_odd_iff_even.2 he)⟩⟩
 ·by_cases hg:R.N g
  ·exact hF (Or.inr ⟨g,hg,e⟩)
  ·exact hF (Or.inl (e.trans (R.mul_id hg (by rw[←e];exact hν0))))
 ·by_cases hg:R.N g
  ·exact hs.2 (ρ m) g hN.1 hg e
  ·exact hF (Or.inl (e.trans (R.mul_id hg (by rw[←e];exact hs0))).symm)
theorem VW {c:S→ S→ G}{f:S→ G}{d:S→ ℕ}{V:S→ Prop}{D:ℕ}
  (hD:∀μ,d μ < D)
  (hd:∀a b,R.N a→ R.N b→ a*b≠0→ d a < d (a*b)∧d b < d (a*b))
  (ha0:∀s,R.Q9 s→ d s=0)
  (hV:∀a b,a*b≠0→ V (a*b)→ V a∧V b)(hV0:¬V 0)
  (hc:∀a b e,R.N a→ R.N b→ R.N e→ a*b*e≠0 → c a b*c (a*b) e=c b e*c a (b*e))
  (hfin:¬∃ρ:ℕ→ S,∀i ≥ 1,R.N (ρ i)∧V (ρ i)∧Cd i (ρ i) (ρ (i+1)) ∧R.Jn i (ρ i) (ρ (i+1)))
  {m:ℕ}{ρ:ℕ→ S}(hm:Odd m)(htk:R.Tk V (m+1) ρ)
  (hmax:∀i,1≤ i→ i≤ m+1→ ∀n' ρ',R.Tk V n' ρ'→ i≤ n' → (∀k,1≤ k→ k < i→ d (ρ' k)=d (ρ k)) → d (ρ' i)≤ d (ρ i)∧(i=m+1→ d (ρ' (m+1))=d (ρ (m+1))→ n'=m+1))
  (hf:∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b) → ¬R.YO (R.JW V (m+1) ρ) (a*b)→ Df c f a b=1) :
  ∃f':S→ G,∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b)→ Df c f' a b=1:=by
 have hm1:1≤ m:=hm.pos;have hstar:=VU (T:=R.JW V (m+1) ρ) hd hV (by
  rintro t ⟨τ,h1,rfl,h⟩;exact⟨h.2.2.2,m+1,τ,hm.add_one,by omega,rfl,fun i h2 h3=>(h.2.1 i h2 h3).1,fun i h2 h3=>(h.2.2.1 i h2 h3).1,PX hd hV0 ha0 hmax htk.2.2.2 h1 h⟩)
 have harr:∀s:Sᵐᵒᵖ,R.op.Q9 s→ R.Q9 s.unop:=fun s hs =>
  ⟨hs.1,fun a b ha hb e=>hs.2 (QX b) (QX a) hb ha
   (QE e)⟩
 obtain⟨f',hf'⟩:=PW (R:=R.op) (c:=fun a b:Sᵐᵒᵖ=>c b.unop a.unop)
  (f:=fun a=>f a.unop) (d:=fun a=>d a.unop) (V:=fun a=>V a.unop)
  (T:={t|t.unop∈R.JW V (m+1) ρ}) (ν:=QX (ρ m)) (D:=D)
  (fun μ=>hD μ.unop)
  (by
   rintro t ⟨τ,-,e,h⟩;have ht:R.Q9 t.unop:=e▸h.2.2.2;exact⟨ht.1,fun a b ha hb e'=>ht.2 b.unop a.unop hb ha (congrArg QY e')⟩)
  (fun a b ha hb h0=>(hd b.unop a.unop hb ha (Y2 h0)).symm)
  (fun a b h0 hv=>(hV b.unop a.unop (Y2 h0) hv).symm)
  (by
   intro a b e ha hb he h0;have h1:e.unop*b.unop*a.unop≠0:=by rw[QA];exact Y2 h0
   exact(hc e.unop b.unop a.unop he hb ha h1).symm)
  (by
   intro q s hq hs hT h0 hv a b ha hb he;exact TF (hstar s.unop q.unop hs hq (TG.1 hT) (Y2 h0) hv b.unop a.unop hb ha
    (congrArg QY he)))
  (by
   rintro t ⟨τ,h1,e,h⟩ ⟨hne,hF⟩;have h2:=(h.2.2.1 m hm1 (Nat.lt_succ_self m)).1.1 hm;rw[h1 m (Nat.lt_succ_self m),e]at h2;rcases hF with e'|⟨g,-,e'⟩
   ·have e1:ρ m=t.unop:=congrArg QY e';obtain⟨x,-,hx⟩:=R.Y3 (a:=t.unop) (by rw[←e1];exact Y2 hne)
    exact(h2 x).1 (e1.trans hx.symm)
   ·exact(h2 g.unop).1 (congrArg QY e'))
  (fun _=>(htk.2.1 m hm1 (Nat.le_succ m)).2)
  (by
   rintro μ t s hμ ht ⟨hμ0,hFt⟩ hs ⟨-,hFs⟩;by_cases hF:ρ m=s.unop∨∃g,R.N g∧ρ m=s.unop*g
   ·refine Or.inr ⟨fun h0=>hV0 ?_,?_⟩
    ·have h3:ρ m=0:=congrArg QY h0;rw[←h3];exact(htk.2.1 m hm1 (Nat.le_succ m)).2
    ·rcases hF with e|⟨g,hg,e⟩
     ·exact Or.inl (QE e)
     ·exact Or.inr ⟨QX g,hg,QE e⟩
   ·refine Or.inl (VV hV hV0 hm htk hμ ht (Y2 hμ0) ?_ (harr s hs) ?_ hF)
    ·rcases hFt with e|⟨g,hg,e⟩
     ·exact Or.inl (congrArg QY e)
     ·exact Or.inr ⟨g.unop,hg,congrArg QY e⟩
    ·rcases hFs with e|⟨g,hg,e⟩
     ·exact Or.inl (congrArg QY e)
     ·exact Or.inr ⟨g.unop,hg,congrArg QY e⟩)
  (by
   rintro⟨σ,h⟩;refine hfin ⟨fun i=>(σ (i+1)).unop,fun i hi=>?_⟩;obtain⟨h1,h2,h3,h4⟩:=h (i+1) (by omega)
   refine⟨h1,h2,⟨fun ho g=>?_,fun he g=>?_⟩,⟨fun ho=>?_,fun he=>?_⟩⟩
   ·have h5:=h3.2 ho.add_one (QX g);exact⟨fun e=>h5.1 (QE e),fun e=>h5.2 (QE e)⟩
   ·have h5:=h3.1 he.add_one (QX g);exact⟨fun e=>h5.1 (QE e),fun e=>h5.2 (QE e)⟩
   ·obtain⟨x,hx,e1,e2⟩:=h4.2 ho.add_one;exact⟨x.unop,hx,congrArg QY e1,congrArg QY e2⟩
   ·obtain⟨x,hx,e1,e2⟩:=h4.1 he.add_one;exact⟨x.unop,hx,congrArg QY e1,congrArg QY e2⟩)
  (by
   intro a b ha hb h0 hv hT;rw[UG];exact hf b.unop a.unop hb ha (Y2 h0) hv fun h=>hT (TG.2 h))
 refine⟨fun a=>f' (QX a),fun a b ha hb h0 hv=>?_⟩;have h1:=hf' (QX b) (QX a) hb ha
  (fun h=>h0 (congrArg QY h)) hv
 exact(UG c (fun x=>f' (QX x)) (QX b) (QX a)).symm.trans h1
theorem VA [Finite S]{c:S→ S→ G}{d:S→ ℕ}{D:ℕ}(hD:∀μ,d μ < D)
  (hd:∀a b,R.N a→ R.N b→ a*b≠0→ d a < d (a*b)∧d b < d (a*b))
  (ha0:∀s,R.Q9 s→ d s=0)
  (hc:∀a b e,R.N a→ R.N b→ R.N e→ a*b*e≠0 → c a b*c (a*b) e=c b e*c a (b*e)) :
  ∀(k:ℕ) (V:S→ Prop),{s|R.Q9 s∧V s}.ncard < k→ ¬V 0 → (∀a b,a*b≠0→ V (a*b)→ V a∧V b)→ (∃L,∀n ρ,R.Tk V n ρ→ n≤ L) → (¬∃ρ:ℕ→ S,∀i ≥ 1,R.N (ρ i)∧V (ρ i)∧Cd i (ρ i) (ρ (i+1)) ∧R.Jn i (ρ i) (ρ (i+1))) → ∃f:S→ G,∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b)→ Df c f a b=1:=by
 intro k
 induction k with
 | zero=>intro V h;exact absurd h (Nat.not_lt_zero _)
 | succ k ih =>
  intro V hk hV0 hV hbd hfin;by_cases hex:∃s,R.Q9 s∧V s
  swap
  ·refine⟨fun _=>1,fun a b _ hb h0 hv=>absurd ?_ hex⟩;have hb0:=QC h0;have hbV:=(hV a b h0 hv).2;rcases LV hd _ b le_rfl hb hb0 with h|⟨x,s,_,hs,rfl⟩
   ·exact⟨b,h,hbV⟩
   ·exact⟨s,hs,(hV x s hb0 hbV).2⟩
  obtain⟨s,hs,hsV⟩:=hex;obtain⟨n,ρ,htk,hmax⟩:=VC hD hs hsV hbd;obtain⟨m,rfl⟩:∃m,n=m+1:=⟨n - 1,by have:=htk.1;omega⟩
  have hmem:ρ (m+1)∈R.JW V (m+1) ρ:=⟨ρ,fun _ _=>rfl,rfl,htk⟩;have hcard:{s|R.Q9 s∧V s∧¬R.YO (R.JW V (m+1) ρ) s}.ncard < k:=by
   have hss:{s|R.Q9 s∧V s∧¬R.YO (R.JW V (m+1) ρ) s} ⊂
     {s|R.Q9 s∧V s}:=by
    refine⟨fun s h=>⟨h.1,h.2.1⟩,fun h=>?_⟩;have h1:ρ (m+1)∈{s|R.Q9 s∧V s} :=⟨htk.2.2.2,(htk.2.1 (m+1) (by omega) le_rfl).2⟩
    exact(h h1).2.2 ⟨_,hmem,Or.inl rfl⟩
   exact lt_of_lt_of_le (Set.ncard_lt_ncard hss (Set.toFinite _)) (Nat.lt_succ_iff.1 hk)
  obtain⟨f,hf⟩:=ih (fun μ=>V μ∧¬R.YO (R.JW V (m+1) ρ) μ) hcard
   (fun h=>hV0 h.1)
   (fun a b h0 h=>⟨⟨(hV a b h0 h.1).1,fun hT=>h.2 (by
     by_cases hb:R.N b
     ·exact LJ hT hb h0
     ·rw[R.mul_id hb h0];exact hT)⟩,⟨(hV a b h0 h.1).2,fun hT=>h.2 (by
     by_cases ha:R.N a
     ·exact LW hT ha h0
     ·rw[R.id_mul ha h0];exact hT)⟩⟩)
   (by
    obtain⟨L,hL⟩:=hbd;exact⟨L,fun n ρ' h=>hL n ρ' ⟨h.1,fun i h1 h2 =>
     ⟨(h.2.1 i h1 h2).1,(h.2.1 i h1 h2).2.1⟩,h.2.2⟩⟩)
   (by
    rintro⟨ρ',h⟩;exact hfin ⟨ρ',fun i hi=>⟨(h i hi).1,(h i hi).2.1.1,(h i hi).2.2⟩⟩)
  have hf₀:∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b) → ¬R.YO (R.JW V (m+1) ρ) (a*b)→ Df c f a b=1 :=fun a b ha hb h0 hv hT=>hf a b ha hb h0 ⟨hv,hT⟩;rcases Nat.even_or_odd m with hm|hm
  ·exact WA hD hd ha0 hV hV0 hc hfin hm htk hmax hf₀
  ·exact VW hD hd ha0 hV hV0 hc hfin hm htk hmax hf₀
theorem trivialize [Finite S]{c:S→ S→ G}{d:S→ ℕ}{V:S→ Prop}{D:ℕ}
  (hD:∀μ,d μ < D)
  (hd:∀a b,R.N a→ R.N b→ a*b≠0→ d a < d (a*b)∧d b < d (a*b))
  (hV:∀a b,a*b≠0→ V (a*b)→ V a∧V b)
  (hc:∀a b e,R.N a→ R.N b→ R.N e→ a*b*e≠0 → c a b*c (a*b) e=c b e*c a (b*e))
  (hbd:∃L,∀n ρ,R.Tk V n ρ→ n≤ L)
  (hfin:¬∃ρ:ℕ→ S,∀i ≥ 1,R.N (ρ i)∧V (ρ i)∧Cd i (ρ i) (ρ (i+1)) ∧R.Jn i (ρ i) (ρ (i+1))) :
  ∃f:S→ G,∀a b,R.N a→ R.N b→ a*b≠0→ V (a*b)→ Df c f a b=1:=by
 classical
 obtain⟨d',h1,h2⟩:∃d':S→ ℕ,(∀s,R.Q9 s→ d' s=0) ∧∀s,¬R.Q9 s→ d' s=d s+1 :=⟨fun s=>if R.Q9 s then 0 else d s+1,fun s hs=>if_pos hs,fun s hs=>if_neg hs⟩
 have h3:∀s,d' s≤ d s+1:=fun s=>by
  by_cases hs:R.Q9 s
  ·rw[h1 s hs];omega
  ·rw[h2 s hs]
 obtain⟨f,hf⟩:=VA (R:=R) (c:=c) (d:=d') (D:=D+1)
  (fun μ=>by have:=h3 μ;have:=hD μ;omega)
  (fun a b ha hb h0=>by
   have e:=h2 (a*b) fun h=>h.2 a b ha hb rfl
   have:=hd a b ha hb h0
   have:=h3 a
   have:=h3 b
   omega)
  h1 hc _ (fun μ=>V μ∧μ≠0) (Nat.lt_succ_self _) (fun h=>h.2 rfl)
  (fun a b h0 h=>⟨⟨(hV a b h0 h.1).1,QB h0⟩,⟨(hV a b h0 h.1).2,QC h0⟩⟩)
  (by
   obtain⟨L,hL⟩:=hbd;exact⟨L,fun n ρ' h=>hL n ρ' ⟨h.1,fun i h1 h2 =>
    ⟨(h.2.1 i h1 h2).1,(h.2.1 i h1 h2).2.1⟩,h.2.2⟩⟩)
  (by
   rintro⟨ρ',h⟩;exact hfin ⟨ρ',fun i hi=>⟨(h i hi).1,(h i hi).2.1.1,(h i hi).2.2⟩⟩)
 exact⟨f,fun a b ha hb h0 hv=>hf a b ha hb h0 ⟨hv,h0⟩⟩
end Rescale
end Ray
section Glue
variable {K A:Type} [Field K][Ring A][Algebra K A]{n:ℕ}{e:Fin n→ A}
 {b:Fin n→ Fin n→ A}
end Glue
section Rays
variable {K A:Type} [Field K][Ring A][Algebra K A]{n:ℕ}{e:Fin n→ A}
structure RH (K:Type){A:Type} [Field K] [Ring A] [Algebra K A]{n:ℕ}(e:Fin n→ A) :
  Prop where
 rep:RepFinite A
 pos:Nonempty (Fin n)
 ne:∀i,e i≠0
 id:∀i,e i*e i=e i
 orth:∀i j,i≠j→ e i*e j=0
 sum:∑ i,e i=1
 loc:∀i (x:A),∃c:K,e i*x*e i - c•e i∈QZ A
 off:∀i j,i≠j→ ∀x:A,e j*x*e i∈QZ A
def Q8 (e:Fin n→ A)(j i:Fin n)(W:Submodule K A):Prop :=(∀w∈W,e j*w*e i=w)∧∀x,∀w∈W,e j*x*w∈W∧w*x*e i∈W
def JK (e:Fin n→ A)(W:Submodule K A):Prop:=∃j i,Q8 e j i W
def rd (W:Submodule K A):Submodule K A:=radK K A*W⊔W*radK K A
def Cor (K:Type){A:Type} [Field K][Ring A][Algebra K A]{n:ℕ}(e:Fin n→ A)
  (j i:Fin n):Submodule K A where
 carrier:={x|e j*x*e i=x}
 add_mem':=fun {x y} hx hy=>by
  change e j*(x+y)*e i=x+y;rw[mul_add,add_mul,hx,hy]
 zero_mem':=by simp
 smul_mem':=fun c x hx=>by
  change e j*(c•x)*e i=c•x;rw[QG,QF,hx]
theorem JJ {x a:A}(hx:x∈radK K A):a*x∈radK K A :=Ideal.mul_mem_left _ _ (show x∈QZ A from hx)
theorem JA {x a:A}(hx:x∈radK K A):x*a∈radK K A :=Ideal.mul_mem_right _ _ (show x∈QZ A from hx)
theorem nak [FiniteDimensional K A]{W:Submodule K A}(h:W≤ rd W):W=⊥:=by
 obtain⟨m,hm⟩:=KJ K (A:=A);have key:∀k,∀w∈W,w∈QZ A ^ k:=by
  intro k
  induction k with
  | zero=>intro w _;rw[Submodule.pow_zero,Ideal.one_eq_top];exact QR
  | succ k ih =>
   have h1:rd W≤ (QZ A ^ (k+1)).restrictScalars K:=by
    refine sup_le (Submodule.mul_le.2 fun j hj w hw=>?_)
     (Submodule.mul_le.2 fun w hw j hj=>?_)
    ·change j*w∈QZ A ^ (k+1);rw[Ideal.IsTwoSided.pow_succ];exact QS hj (ih w hw)
    ·change w*j∈QZ A ^ (k+1);rw[Submodule.pow_succ];exact QS (ih w hw) hj
   exact fun w hw=>h1 (h hw)
 exact(Submodule.eq_bot_iff _).2 fun w hw=>hm w (key m w hw)
namespace Q8
variable {j i l l' j' i':Fin n}{U V W X Y:Submodule K A}
theorem lu (H:RH K e)(h:Q8 e j i W){w:A}(hw:w∈W):e j*w=w:=by
 rw[←h.1 w hw,←QA,←QA,H.id]
theorem ru (H:RH K e)(h:Q8 e j i W){w:A}(hw:w∈W):w*e i=w:=by
 rw[←h.1 w hw,QA,H.id]
theorem mk' (h1:∀w∈W,e j*w=w)(h2:∀w∈W,w*e i=w)
  (h3:∀x,∀w∈W,e j*x*w∈W)(h4:∀x,∀w∈W,w*x*e i∈W):Q8 e j i W :=⟨fun w hw=>by rw[h1 w hw,h2 w hw],fun x w hw=>⟨h3 x w hw,h4 x w hw⟩⟩
theorem mul (H:RH K e)(hU:Q8 e j l U)(hV:Q8 e l' i V):Q8 e j i (U*V):=by
 refine mk' (fun w hw=>?_) (fun w hw=>?_) (fun x w hw=>?_) (fun x w hw=>?_)
 ·refine Submodule.mul_induction_on hw (fun u hu v _=>?_) fun x y hx hy=>?_
  ·rw[←QA,hU.lu H hu]
  ·rw[mul_add,hx,hy]
 ·refine Submodule.mul_induction_on hw (fun u _ v hv=>?_) fun x y hx hy=>?_
  ·rw[QA,hV.ru H hv]
  ·rw[add_mul,hx,hy]
 ·refine Submodule.mul_induction_on hw (fun u hu v hv=>?_) fun x y hx hy=>?_
  ·rw[←QA];exact QD (hU.2 x u hu).1 hv
  ·rw[mul_add];exact add_mem hx hy
 ·refine Submodule.mul_induction_on hw (fun u hu v hv=>?_) fun x y hx hy=>?_
  ·rw[QA,QA,←QA v];exact QD hu (hV.2 x v hv).2
  ·rw[add_mul,add_mul];exact add_mem hx hy
theorem J0 (H:RH K e)(hU:Q8 e j l U)(hV:Q8 e l' i V)(X:Submodule K A) :
  Q8 e j i (U*X*V):=by
 refine mk' (fun w hw=>?_) (fun w hw=>?_) (fun x w hw=>?_) (fun x w hw=>?_)
 ·rw[QA U X V]at hw;refine Submodule.mul_induction_on hw (fun u hu v _=>?_) fun x y hx hy=>?_
  ·rw[←QA,hU.lu H hu]
  ·rw[mul_add,hx,hy]
 ·refine Submodule.mul_induction_on hw (fun u _ v hv=>?_) fun x y hx hy=>?_
  ·rw[QA,hV.ru H hv]
  ·rw[add_mul,hx,hy]
 ·rw[QA U X V]at hw ⊢;refine Submodule.mul_induction_on hw (fun u hu v hv=>?_) fun x y hx hy=>?_
  ·have:e j*x*(u*v)=e j*x*u*v:=by simp only[QA]
   rw[this];exact QD (hU.2 x u hu).1 hv
  ·rw[mul_add];exact add_mem hx hy
 ·refine Submodule.mul_induction_on hw (fun u hu v hv=>?_) fun x y hx hy=>?_
  ·have:u*v*x*e i=u*(v*x*e i):=by simp only[QA]
   rw[this];exact QD hu (hV.2 x v hv).2
  ·rw[add_mul,add_mul];exact add_mem hx hy
theorem cor (H:RH K e)(j i:Fin n):Q8 e j i (Cor K e j i):=by
 refine⟨fun w hw=>hw,fun x w hw=>⟨?_,?_⟩⟩
 ·have hw':e j*w*e i=w:=hw;change e j*(e j*x*w)*e i=e j*x*w;rw[←hw'];simp only[←QA,H.id];simp only[QA,H.id]
 ·have hw':e j*w*e i=w:=hw;change e j*(w*x*e i)*e i=w*x*e i;rw[←hw'];simp only[←QA,H.id];simp only[QA,H.id]
theorem J9 (h:Q8 e j i W):W≤ Cor K e j i:=fun w hw=>h.1 w hw
theorem JV (h:Q8 e j i W):Q8 e j i (W⊓rd W):=by
 refine⟨fun w hw=>h.1 w hw.1,fun x w hw=>⟨⟨(h.2 x w hw.1).1,?_⟩,⟨(h.2 x w hw.1).2,?_⟩⟩⟩
 ·obtain⟨y,hy,z,hz,rfl⟩:=Submodule.mem_sup.1 hw.2;rw[mul_add];refine add_mem (QH ?_) (QK ?_)
  ·refine Submodule.mul_induction_on hy (fun u hu v hv=>?_) fun x y hx hy=>?_
   ·rw[←QA];exact QD (JJ hu) hv
   ·rw[mul_add];exact add_mem hx hy
  ·refine Submodule.mul_induction_on hz (fun u hu v hv=>?_) fun x y hx hy=>?_
   ·rw[←QA];exact QD (h.2 _ u hu).1 hv
   ·rw[mul_add];exact add_mem hx hy
 ·obtain⟨y,hy,z,hz,rfl⟩:=Submodule.mem_sup.1 hw.2;rw[add_mul,add_mul];refine add_mem (QH ?_) (QK ?_)
  ·refine Submodule.mul_induction_on hy (fun u hu v hv=>?_) fun x y hx hy=>?_
   ·rw[QA,QA,←QA v];exact QD hu (h.2 _ v hv).2
   ·rw[add_mul,add_mul];exact add_mem hx hy
  ·refine Submodule.mul_induction_on hz (fun u hu v hv=>?_) fun x y hx hy=>?_
   ·rw[QA,QA,←QA v];exact QD hu (JA (JA hv))
   ·rw[add_mul,add_mul];exact add_mem hx hy
theorem uniq (H:RH K e)(h:Q8 e j i W)(h':Q8 e j' i' W)(h0:W≠⊥) :
  j=j'∧i=i':=by
 obtain⟨w,hw,hw0⟩:=(Submodule.ne_bot_iff _).1 h0;constructor
 ·by_contra hne;apply hw0;rw[←h.lu H hw,←h'.lu H hw,←QA,H.orth _ _ hne,zero_mul]
 ·by_contra hne;apply hw0;rw[←h'.ru H hw,←h.ru H hw,QA,H.orth _ _ hne,mul_zero]
theorem cases [FiniteDimensional K A](H:RH K e)(h:Q8 e j i W) :
  W≤ radK K A∨(j=i∧W=Cor K e i i):=by
 rw[or_iff_not_imp_left];intro hn;obtain⟨w,hw,hwJ⟩:=Set.not_subset.1 hn;have hji:j=i:=by
  by_contra hne;exact hwJ (by
   change w∈QZ A;rw[←h.1 w hw];exact H.off i j (Ne.symm hne) w)
 subst hji;refine⟨rfl,le_antisymm h.J9 fun y hy=>?_⟩;obtain⟨c,hc⟩:=H.loc j w;rw[h.1 w hw]at hc;have hc0:c≠0:=by
  rintro rfl;rw[zero_smul,sub_zero]at hc;exact hwJ hc
 obtain⟨m,hm⟩:=KJ K (A:=A);have hs:IsNilpotent (1 - ((1:A) - e j+c⁻¹•w)):=by
  refine⟨m,hm _ ?_⟩;have h1:(1 - ((1:A) - e j+c⁻¹•w))=-(c⁻¹•(w - c•e j)):=by rw[smul_sub,smul_smul,inv_mul_cancel₀ hc0,one_smul];abel
  rw[h1];exact Ideal.pow_mem_pow (neg_mem ((radK K A).smul_mem c⁻¹ hc)) m
 have hu:IsUnit ((1:A) - e j+c⁻¹•w):=by simpa using hs.isUnit_one_sub
 obtain⟨u,hu⟩:=hu.exists_left_inv;have h2:u*(c⁻¹•w)=e j:=by
  have:(1 - e j+c⁻¹•w)*e j=c⁻¹•w:=by rw[add_mul,sub_mul,one_mul,H.id,sub_self,zero_add,QF,h.ru H hw]
  rw[←this,←QA,hu,one_mul]
 have h3:e j∈W:=by
  have:=(h.2 u _ (W.smul_mem c⁻¹ hw)).1
  rwa [QA,h2,H.id]at this
 have:=(h.2 y _ h3).2
 have hy':e j*y*e j=y:=hy;rwa [hy']at this
theorem XF [FiniteDimensional K A](H:RH K e)(hX:Q8 e j i X)(hY:Q8 e j i Y)
  (hXJ:X≤ radK K A)(hYJ:Y≤ radK K A):X≤ Y∨Y≤ X:=by
 by_contra hcon;rw[not_or]at hcon;obtain⟨w₁,h1,h1n,h1l,h1r⟩:=L0 (p:=e i) (q:=e j) X Y
  (fun x w hw=>(hX.2 x w hw).1) (fun x w hw=>(hX.2 x w hw).2) hcon.1
 obtain⟨w₂,h2,h2n,h2l,h2r⟩:=L0 (p:=e i) (q:=e j) Y X
  (fun x w hw=>(hY.2 x w hw).1) (fun x w hw=>(hY.2 x w hw).2) hcon.2
 refine kronecker H.rep (H.id i) (H.id j) (H.ne i) (H.loc i) (H.loc j) (X⊓Y)
  (fun w hw=>hXJ hw.1) (fun w hw=>hX.ru H hw.1) (fun w hw=>hX.lu H hw.1)
  (fun x w hw=>⟨(hX.2 x w hw.1).1,(hY.2 x w hw.2).1⟩) (hXJ h1) (hYJ h2)
  (hX.ru H h1) (hY.ru H h2) (hX.lu H h1) (hY.lu H h2)
  (fun x hx=>⟨(hX.2 x _ h1).1,h1l x hx⟩) (fun x hx=>⟨h2l x hx,(hY.2 x _ h2).1⟩)
  (fun x hx=>⟨(hX.2 x _ h1).2,h1r x hx⟩) (fun x hx=>⟨h2r x hx,(hY.2 x _ h2).2⟩) ?_
 intro c₁ c₂ hc;constructor
 ·by_contra h;apply h1n
  have:=(Submodule.add_mem_iff_left Y (Y.smul_mem c₂ h2)).1 hc.2
  exact(Submodule.smul_mem_iff Y h).1 this
 ·by_contra h;apply h2n
  have:=(Submodule.add_mem_iff_right X (X.smul_mem c₁ h1)).1 hc.1
  exact(Submodule.smul_mem_iff X h).1 this
theorem chain [FiniteDimensional K A](H:RH K e)(hX:Q8 e j i X)(hY:Q8 e j i Y) :
  X≤ Y∨Y≤ X:=by
 rcases hX.cases H with h1|⟨h1,h1'⟩
 ·rcases hY.cases H with h2|⟨h2,h2'⟩
  ·exact hX.XF H hY h1 h2
  ·subst h2;rw[h2'];exact Or.inl hX.J9
 ·subst h1;rw[h1'];exact Or.inr hY.J9
theorem J1 [FiniteDimensional K A](H:RH K e)(h:Q8 e j i W){g:A}(hg:g∈W)
  (hgr:g∉rd W){w:A}(hw:w∈W):∃c:K,w - c•g∈rd W:=by
 rcases h.cases H with hJ|⟨hji,hC⟩
 ·by_contra hcon;push Not at hcon;refine kronecker H.rep (H.id i) (H.id j) (H.ne i) (H.loc i) (H.loc j) (W⊓rd W)
   (fun w hw=>hJ hw.1) (fun w hw=>h.ru H hw.1) (fun w hw=>h.lu H hw.1)
   (fun x w hw=>((h.JV).2 x w hw).1) (hJ hg) (hJ hw)
   (h.ru H hg) (h.ru H hw) (h.lu H hg) (h.lu H hw)
   (fun x hx=>⟨(h.2 x _ hg).1,QH (QD (JJ hx) hg)⟩)
   (fun x hx=>⟨(h.2 x _ hw).1,QH (QD (JJ hx) hw)⟩)
   (fun x hx=>⟨(h.2 x _ hg).2,by rw[QA];exact QK (QD hg (JA hx))⟩)
   (fun x hx=>⟨(h.2 x _ hw).2,by rw[QA];exact QK (QD hw (JA hx))⟩) ?_
  intro c₁ c₂ hc;have h2:c₂=0:=by
   by_contra h2;apply hcon (-(c₂⁻¹*c₁))
   have:=(rd W).smul_mem c₂⁻¹ hc.2
   rw[smul_add,smul_smul,smul_smul,inv_mul_cancel₀ h2,one_smul]at this;rwa [neg_smul,sub_neg_eq_add,add_comm]
  subst h2;refine⟨?_,rfl⟩;by_contra h1;apply hgr
  have:=hc.2
  rw[zero_smul,add_zero]at this;exact(Submodule.smul_mem_iff _ h1).1 this
 ·subst hji;have hr:∀y∈W,∃c:K,y - c•e j∈rd W:=by
   intro y hy;obtain⟨c,hc⟩:=H.loc j y;rw[h.1 y hy]at hc;refine⟨c,QH ?_⟩;have he:e j∈W:=by
    rw[hC];change e j*e j*e j=e j;rw[H.id,H.id]
   have:y - c•e j=(y - c•e j)*e j:=by rw[sub_mul,h.ru H hy,QF,H.id]
   rw[this];exact QD hc he
  obtain⟨c,hc⟩:=hr g hg;obtain⟨c',hc'⟩:=hr w hw;have hc0:c≠0:=by
   rintro rfl;exact hgr (by simpa using hc)
  refine⟨c'*c⁻¹,?_⟩
  have:w - (c'*c⁻¹)•g=(w - c'•e j) - (c'*c⁻¹)•(g - c•e j):=by rw[smul_sub,smul_smul,QA,inv_mul_cancel₀ hc0,mul_one];abel
  rw[this];exact sub_mem hc' ((rd W).smul_mem _ hc)
theorem Y7 [FiniteDimensional K A](H:RH K e)(hX:Q8 e j i X)(hY:Q8 e j i Y)
  (h:¬X≤ Y):Y≤ rd X:=by
 have hYX:Y≤ X:=(hX.chain H hY).resolve_left h;by_contra hn;obtain⟨y,hy,hyr⟩:=Set.not_subset.1 hn;apply h;intro x hx;obtain⟨c,hc⟩:=hX.J1 H (hYX hy) hyr hx;have h1:x - c•y∈X⊓rd X:=⟨sub_mem hx (X.smul_mem c (hYX hy)),hc⟩;rcases hX.JV.chain H hY with h2|h2
 ·have:=add_mem (h2 h1) (Y.smul_mem c hy)
  rwa [sub_add_cancel]at this
 ·exact absurd (h2 hy).2 hyr
end Q8
noncomputable def star (U V:Submodule K A):Submodule K A :=open Classical in if U*radK K A*V < U*V then U*V else ⊥
theorem JM {U V:Submodule K A}(h:U*radK K A*V < U*V):star U V=U*V:=by
 unfold star;exact if_pos h
theorem J4 {U V:Submodule K A}(h:¬U*radK K A*V < U*V):star U V=⊥:=by
 unfold star;exact if_neg h
theorem WO {U V:Submodule K A}(h:star U V≠⊥) :
  U*radK K A*V < U*V∧star U V=U*V:=by
 by_cases h1:U*radK K A*V < U*V
 ·exact⟨h1,JM h1⟩
 ·exact absurd (J4 h1) h
theorem P6 (V:Submodule K A):star ⊥ V=⊥:=by
 rw[J4];rw[Submodule.bot_mul,Submodule.bot_mul];exact lt_irrefl _
theorem P7 (V:Submodule K A):star V ⊥=⊥:=by
 rw[J4];rw[Submodule.mul_bot,Submodule.mul_bot];exact lt_irrefl _
theorem JI (H:RH K e){j l l' i:Fin n}{U V:Submodule K A}(hU:Q8 e j l U)
  (hV:Q8 e l' i V)(h:U*V≠⊥):l=l':=by
 by_contra hne;apply h;rw[eq_bot_iff,Submodule.mul_le];intro u hu v hv;rw[←hU.ru H hu,←hV.lu H hv,QA,←QA (e l),H.orth _ _ hne,zero_mul,mul_zero];exact zero_mem _
theorem NX (H:RH K e){j l i:Fin n}{U V:Submodule K A}(hU:Q8 e j l U)
  (hV:Q8 e l i V):U*radK K A*V≤ U*V:=by
 rw[QA,Submodule.mul_le];intro u hu m hm;refine Submodule.mul_induction_on hm (fun x _ v hv=>?_) fun x y hx hy=>?_
 ·have:u*(x*v)=u*(e l*x*v):=by
   conv_lhs=>rw[←hU.ru H hu]
   simp only[QA]
  rw[this];exact QD hu (hV.2 x v hv).1
 ·rw[mul_add];exact add_mem hx hy
theorem K5 (H:RH K e){U V:Submodule K A}(hU:JK e U)(hV:JK e V)
  (h:¬U*radK K A*V < U*V):U*V≤ U*radK K A*V:=by
 obtain⟨j,l,hU⟩:=hU;obtain⟨l',i,hV⟩:=hV;by_cases h0:U*V=⊥
 ·rw[h0];exact bot_le
 ·obtain rfl:=JI H hU hV h0;by_contra hn;exact h (lt_of_le_not_ge (NX H hU hV) hn)
theorem JK.star (H:RH K e){U V:Submodule K A}(hU:JK e U)(hV:JK e V) :
  JK e (star U V):=by
 obtain⟨j,l,hU⟩:=hU;obtain⟨l',i,hV⟩:=hV;refine⟨j,i,?_⟩;by_cases h:U*radK K A*V < U*V
 ·rw[JM h];exact hU.mul H hV
 ·rw[J4 h];exact⟨fun w hw=>by rw[(QI K).1 hw];simp,fun x w hw=>by rw[(QI K).1 hw];simp⟩
theorem VX (H:RH K e):JK (K:=K) e ⊥:=by
 obtain⟨i⟩:=H.pos;exact⟨i,i,fun w hw=>by rw[(QI K).1 hw];simp,fun x w hw=>by rw[(QI K).1 hw];simp⟩
theorem XG [FiniteDimensional K A](H:RH K e){U V W:Submodule K A}(hU:JK e U)
  (hV:JK e V)(hW:JK e W)(X:Submodule K A)(hX:X=U*V*W) :
  ((U*radK K A*V*W < X∧U*V*radK K A*W < X)→ star (star U V) W=X) ∧(¬(U*radK K A*V*W < X∧U*V*radK K A*W < X)→ star (star U V) W=⊥):=by
 subst hX;by_cases h1:U*radK K A*V < U*V
 ·rw[JM h1];by_cases h2:U*V*radK K A*W < U*V*W
  ·refine⟨fun _=>JM h2,fun h=>absurd ⟨?_,h2⟩ h⟩;obtain⟨j,l,hU⟩:=hU;obtain⟨l',m,hV⟩:=hV;obtain⟨m',i,hW⟩:=hW;have hUV:=hU.mul H hV;have hX:=hUV.mul H hW;have a:U*radK K A*V≤ rd (U*V):=hUV.Y7 H (hU.J0 H hV _) h1.not_ge;have b:U*V*radK K A*W≤ rd (U*V*W) :=hX.Y7 H (hUV.J0 H hW _) h2.not_ge;have c:U*radK K A*V*W≤ rd (U*V*W):=by
    refine(mul_le_mul' a le_rfl).trans ?_;rw[rd,Submodule.sup_mul];exact sup_le (by rw[QA];exact le_sup_left) b
   refine lt_of_le_not_ge (mul_le_mul' h1.le le_rfl) fun h3=>?_;rw[nak (h3.trans c)]at h2;exact not_lt_bot h2
  ·exact⟨fun h=>absurd h.2 h2,fun _=>J4 h2⟩
 ·rw[J4 h1,P6];refine⟨fun h=>absurd ?_ h.1.not_ge,fun _=>rfl⟩;exact mul_le_mul' (K5 H hU hV h1) le_rfl
theorem XH [FiniteDimensional K A](H:RH K e){U V W:Submodule K A}(hU:JK e U)
  (hV:JK e V)(hW:JK e W)(X:Submodule K A)(hX:X=U*V*W) :
  ((U*radK K A*V*W < X∧U*V*radK K A*W < X)→ star U (star V W)=X) ∧(¬(U*radK K A*V*W < X∧U*V*radK K A*W < X)→ star U (star V W)=⊥):=by
 subst hX;have e1:U*radK K A*(V*W)=U*radK K A*V*W:=by simp only[QA]
 have e2:U*(V*W)=U*V*W:=by simp only[QA]
 have e3:U*(V*radK K A*W)=U*V*radK K A*W:=by simp only[QA]
 by_cases h1:V*radK K A*W < V*W
 ·rw[JM h1];by_cases h2:U*radK K A*V*W < U*V*W
  ·refine⟨fun _=>by rw[JM (by rwa [e1,e2]),e2],fun h=>absurd ⟨h2,?_⟩ h⟩
   obtain⟨j,l,hU⟩:=hU;obtain⟨l',m,hV⟩:=hV;obtain⟨m',i,hW⟩:=hW;have hVW:=hV.mul H hW;have hX:=(hU.mul H hV).mul H hW;have a:V*radK K A*W≤ rd (V*W):=hVW.Y7 H (hV.J0 H hW _) h1.not_ge;have b:U*radK K A*V*W≤ rd (U*V*W) :=hX.Y7 H (e1▸hU.J0 H hVW _) h2.not_ge;have c:U*V*radK K A*W≤ rd (U*V*W):=by
    rw[←e3];refine(mul_le_mul' le_rfl a).trans ?_;rw[rd,Submodule.mul_sup];refine sup_le (by rw[←QA,e1];exact b) ?_
    rw[←QA,e2];exact le_sup_right
   refine lt_of_le_not_ge ?_ fun h3=>?_
   ·rw[←e3,←e2];exact mul_le_mul' le_rfl h1.le
   ·rw[nak (h3.trans c)]at h2;exact not_lt_bot h2
  ·exact⟨fun h=>absurd h.1 h2,fun _=>J4 (by rwa [e1,e2])⟩
 ·rw[J4 h1,P7];refine⟨fun h=>absurd ?_ h.2.not_ge,fun _=>rfl⟩;rw[←e3,←e2];exact mul_le_mul' le_rfl (K5 H hV hW h1)
def Q_S (_:RH K e):Type:={W:Submodule K A // JK e W}
noncomputable instance Q_sg [FiniteDimensional K A](H:RH K e):SemigroupWithZero (Q_S H) where
 mul U V:=⟨star U.1 V.1,U.2.star H V.2⟩
 zero:=⟨⊥,VX H⟩
 mul_assoc U V W:=by
  apply Subtype.ext;change star (star U.1 V.1) W.1=star U.1 (star V.1 W.1);have h1:=XG H U.2 V.2 W.2 _ rfl;have h2:=XH H U.2 V.2 W.2 _ rfl;by_cases h:(U.1*radK K A*V.1*W.1 < U.1*V.1*W.1 ∧U.1*V.1*radK K A*W.1 < U.1*V.1*W.1)
  ·rw[h1.1 h,h2.1 h]
  ·rw[h1.2 h,h2.2 h]
 zero_mul V:=Subtype.ext (P6 V.1)
 mul_zero V:=Subtype.ext (P7 V.1)
theorem KH [FiniteDimensional K A](H:RH K e)(U V:Q_S H):(U*V).1=star U.1 V.1:=rfl
theorem YF [FiniteDimensional K A](H:RH K e){U:Q_S H}:U≠0↔U.1≠⊥ :=⟨fun h h1=>h (Subtype.ext h1),fun h h1=>h (congrArg Subtype.val h1)⟩
theorem Y4 [FiniteDimensional K A](H:RH K e){U V:Q_S H}(h:U*V≠0) :
  U.1*radK K A*V.1 < U.1*V.1∧(U*V).1=U.1*V.1:=WO ((YF H).1 h)
theorem NY (H:RH K e){j i:Fin n}{W:Submodule K A}(h:Q8 e j i W) :
  Cor K e j j*W=W:=by
 refine le_antisymm (Submodule.mul_le.2 fun x hx w hw=>?_) fun w hw=>?_
 ·have hx':e j*x*e j=x:=hx;rw[←hx',QA,h.lu H hw];exact(h.2 x w hw).1
 ·rw[←h.lu H hw];exact QD (show e j*e j*e j=e j by rw[H.id,H.id]) hw
theorem NZ (H:RH K e){j i:Fin n}{W:Submodule K A}(h:Q8 e j i W) :
  W*Cor K e i i=W:=by
 refine le_antisymm (Submodule.mul_le.2 fun w hw x hx=>?_) fun w hw=>?_
 ·have hx':e i*x*e i=x:=hx;rw[←hx',QA,←QA,h.ru H hw,←QA];exact(h.2 x w hw).2
 ·rw[←h.ru H hw];exact QD hw (show e i*e i*e i=e i by rw[H.id,H.id])
theorem KS [FiniteDimensional K A](H:RH K e){j i:Fin n}{W:Submodule K A}
  (h:Q8 e j i W)(h0:W≠⊥):star (Cor K e j j) W=W:=by
 have h1:=NY H h;rw[JM,h1];refine lt_of_le_not_ge (NX H (Q8.cor H j j) h) fun h2=>h0 (nak ?_);rw[h1]at h2;exact h2.trans ((mul_le_mul' (Submodule.mul_le.2 fun x _ y hy=>JJ hy) le_rfl).trans
  le_sup_left)
theorem K6 [FiniteDimensional K A](H:RH K e){j i:Fin n}{W:Submodule K A}
  (h:Q8 e j i W)(h0:W≠⊥):star W (Cor K e i i)=W:=by
 have h1:=NZ H h;rw[JM,h1];refine lt_of_le_not_ge (NX H h (Q8.cor H i i)) fun h2=>h0 (nak ?_);rw[h1,QA]at h2;exact h2.trans ((mul_le_mul' le_rfl (Submodule.mul_le.2 fun x hx y _=>JA hx)).trans
  le_sup_right)
theorem P8 [FiniteDimensional K A](H:RH K e){j l i:Fin n}{U V W:Submodule K A}
  (hU:Q8 e j l U)(hV:Q8 e l i V)(hW:Q8 e l i W)(h:U*V=U*W)
  (h1:U*radK K A*W < U*W):W≤ V:=by
 by_contra hn;have h2:=mul_le_mul' (le_refl U) (hW.Y7 H hV hn);rw[h,rd,Submodule.mul_sup,←QA,←QA]at h2;have h3:=nak (h2.trans (sup_le ((hU.mul H hW).Y7 H (hU.J0 H hW _) h1.not_ge)
  le_sup_right))
 rw[h3]at h1;exact not_lt_bot h1
theorem P9 [FiniteDimensional K A](H:RH K e){j l i:Fin n}{U V W:Submodule K A}
  (hU:Q8 e l i U)(hV:Q8 e j l V)(hW:Q8 e j l W)(h:V*U=W*U)
  (h1:W*radK K A*U < W*U):W≤ V:=by
 by_contra hn;have h2:=mul_le_mul' (hW.Y7 H hV hn) (le_refl U);rw[h,rd,Submodule.sup_mul,QA]at h2;have h3:=nak (h2.trans (sup_le le_sup_left
  ((hW.mul H hU).Y7 H (hW.J0 H hU _) h1.not_ge)))
 rw[h3]at h1;exact not_lt_bot h1
def YA [FiniteDimensional K A](H:RH K e):Ray (Q_S H) where
 N U:=∀i,U.1≠Cor K e i i
 N_mul {U V} hU _ h0 i hi:=by
  obtain⟨j,l,hU'⟩:=U.2;have h1:U.1≤ radK K A:=(hU'.cases H).resolve_right fun h=>hU l h.2;have h2:Cor K e i i≤ radK K A:=by
   rw[←hi,(Y4 H h0).2];exact Submodule.mul_le.2 fun x hx y _=>JA (h1 hx)
  exact H.ne i (J7 (H.id i) (h2 (show e i*e i*e i=e i by rw[H.id,H.id])))
 id_mul {U V} hU h0:=by
  push Not at hU;obtain⟨i,hi⟩:=hU;obtain⟨l,m,hV⟩:=V.2;obtain⟨h1,h2⟩:=Y4 H h0;have h3:=(YF H).1 h0;rw[h2,hi]at h3;obtain rfl:=JI H (Q8.cor H i i) hV h3;apply Subtype.ext;rw[h2,hi,NY H hV]
 mul_id {U V} hU h0:=by
  push Not at hU;obtain⟨i,hi⟩:=hU;obtain⟨l,m,hV⟩:=V.2;obtain⟨h1,h2⟩:=Y4 H h0;have h3:=(YF H).1 h0;rw[h2,hi]at h3;obtain rfl:=JI H hV (Q8.cor H i i) h3;apply Subtype.ext;rw[h2,hi,NZ H hV]
 Y9 {U} h0:=by
  obtain⟨j,i,hU⟩:=U.2;exact⟨⟨Cor K e j j,j,j,Q8.cor H j j⟩,fun h=>h j rfl,Subtype.ext (KS H hU ((YF H).1 h0))⟩
 Y3 {U} h0:=by
  obtain⟨j,i,hU⟩:=U.2;exact⟨⟨Cor K e i i,i,i,Q8.cor H i i⟩,fun h=>h i rfl,Subtype.ext (K6 H hU ((YF H).1 h0))⟩
 YH {U V W} h h0:=by
  obtain⟨h1,h2⟩:=Y4 H h0;obtain⟨h3,h4⟩:=Y4 H (h▸h0);have h5:U.1*V.1=U.1*W.1:=by rw[←h2,←h4,h]
  have h6:U.1*V.1≠⊥:=h2▸(YF H).1 h0;obtain⟨j,l,hU⟩:=U.2;obtain⟨l',i,hV⟩:=V.2;obtain⟨l'',i',hW⟩:=W.2;obtain rfl:=JI H hU hV h6;obtain rfl:=JI H hU hW (h5▸h6);obtain rfl:=((hU.mul H hV).uniq H (h5▸hU.mul H hW) h6).2;exact Subtype.ext (le_antisymm (P8 H hU hW hV h5.symm h1) (P8 H hU hV hW h5 h3))
 YE {V W U} h h0:=by
  obtain⟨h1,h2⟩:=Y4 H h0;obtain⟨h3,h4⟩:=Y4 H (h▸h0);have h5:V.1*U.1=W.1*U.1:=by rw[←h2,←h4,h]
  have h6:V.1*U.1≠⊥:=h2▸(YF H).1 h0;obtain⟨l,i,hU⟩:=U.2;obtain⟨j,l',hV⟩:=V.2;obtain⟨j',l'',hW⟩:=W.2;obtain rfl:=JI H hV hU h6;obtain rfl:=JI H hW hU (h5▸h6);obtain rfl:=((hV.mul H hU).uniq H (h5▸hW.mul H hU) h6).1;exact Subtype.ext (le_antisymm (P9 H hU hW hV h5.symm h1) (P9 H hU hV hW h5 h3))
instance Q_fin [FiniteDimensional K A] (H:RH K e):Finite (Q_S H):=by
 classical
 let f:Q_S H→ (Fin n × Fin n) × Fin (Q0 K A+1):=fun U =>
  ((U.2.choose,U.2.choose_spec.choose),⟨Q0 K U.1,Nat.lt_succ_of_le (Submodule.finrank_le _)⟩)
 refine Finite.of_injective f fun U V h=>?_;have h1:U.2.choose=V.2.choose:=congrArg (fun p=>p.1.1) h;have h2:U.2.choose_spec.choose=V.2.choose_spec.choose:=congrArg (fun p=>p.1.2) h;have h3:Q0 K U.1=Q0 K V.1:=congrArg (fun p=>p.2.1) h;have hU:=U.2.choose_spec.choose_spec;have hV':∀j i,j=V.2.choose→ i=V.2.choose_spec.choose→ Q8 e j i V.1:=by rintro _ _ rfl rfl;exact V.2.choose_spec.choose_spec
 have hV:=hV' _ _ h1 h2;apply Subtype.ext;rcases hU.chain H hV with h4|h4
 ·exact Submodule.eq_of_le_of_finrank_eq h4 h3
 ·exact(Submodule.eq_of_le_of_finrank_eq h4 h3.symm).symm
def Q_b (H:RH K e) [FiniteDimensional K A](g:Submodule K A→ A)(s:{s:Q_S H // s≠0}) :
  A:=g s.1.1
def Gen (e:Fin n→ A)(g:Submodule K A→ A):Prop :=∀W,JK e W→ W≠⊥→ g W∈W∧g W∉rd W
theorem TW [FiniteDimensional K A](H:RH K e){g:Submodule K A→ A}(hg:Gen e g) :
  ∀(N:ℕ) (j i:Fin n) (W:Submodule K A),Q8 e j i W→ Q0 K W < N → W≤ Q4 K (Q_b H g '' {s|s.1.1≤ W}):=by
 intro N
 induction N with
 | zero=>intro j i W _ h;exact absurd h (Nat.not_lt_zero _)
 | succ N ih =>
  intro j i W hW hN;by_cases h0:W=⊥
  ·rw[h0];exact bot_le
  obtain⟨h1,h2⟩:=hg W ⟨j,i,hW⟩ h0;have hlt:W⊓rd W < W:=lt_of_le_not_ge inf_le_left fun h=>h0 (nak (h.trans inf_le_right));have h3:=ih j i _ hW.JV (by
   have:=QU hlt
   omega)
  intro w hw;obtain⟨c,hc⟩:=hW.J1 H h1 h2 hw;have h4:=h3 ⟨sub_mem hw (W.smul_mem c h1),hc⟩;have h5:=Submodule.span_mono (R:=K) (Set.image_mono (f:=Q_b H g)
   (fun s hs=>le_trans (show s.1.1≤ W⊓rd W from hs) inf_le_left :
    {s:{s:Q_S H // s≠0}|s.1.1≤ W⊓rd W} ⊆ {s|s.1.1≤ W})) h4
  have h6:g W∈Q4 K (Q_b H g '' {s|s.1.1≤ W}) :=Submodule.subset_span ⟨⟨⟨W,j,i,hW⟩,(YF H).2 h0⟩,le_refl W,rfl⟩
  have:=add_mem h5 (QJ _ c h6)
  rwa [sub_add_cancel]at this
theorem ZA [FiniteDimensional K A](H:RH K e){g:Submodule K A→ A}(hg:Gen e g) :
  ⊤≤ Q4 K (Set.range (Q_b H g)):=by
 intro x _;have hx:x=∑ j,∑ i,e j*x*e i:=by
  simp_rw [←Finset.mul_sum,H.sum,mul_one,←Finset.sum_mul,H.sum,one_mul]
 rw[hx];refine Submodule.sum_mem _ fun j _=>Submodule.sum_mem _ fun i _=>?_;refine Submodule.span_mono (Set.image_subset_range _ _)
  (TW H hg _ j i _ (Q8.cor H j i) (Nat.lt_succ_self _) ?_)
 change e j*(e j*x*e i)*e i=e j*x*e i;simp only[←QA,H.id];simp only[QA,H.id]
theorem Z1 [FiniteDimensional K A](H:RH K e){g:Submodule K A→ A}(hg:Gen e g) :
  LinearIndependent K (Q_b H g):=by
 classical
 rw[linearIndependent_iff'];intro s c hc;by_contra hcon;push Not at hcon;obtain⟨Y,hY,hY0⟩:=hcon;obtain⟨X,hX,hmax⟩:=Finset.exists_max_image (s.filter fun X=>c X≠0)
  (fun X=>Q0 K X.1.1) ⟨Y,Finset.mem_filter.2 ⟨hY,hY0⟩⟩
 obtain⟨hXs,hX0⟩:=Finset.mem_filter.1 hX;obtain⟨j,i,hR⟩:=X.1.2;obtain⟨h1,h2⟩:=hg X.1.1 X.1.2 ((YF H).1 X.2);have h3:∑ Z∈s,e j*(c Z•Q_b H g Z)*e i=0:=by rw[←Finset.sum_mul,←Finset.mul_sum,hc,mul_zero,zero_mul]
 rw[←Finset.add_sum_erase s _ hXs]at h3;have h4:∑ Z∈s.erase X,e j*(c Z•Q_b H g Z)*e i∈rd X.1.1:=by
  refine Submodule.sum_mem _ fun Z hZ=>?_;obtain⟨hZX,hZs⟩:=Finset.mem_erase.1 hZ;by_cases hZ0:c Z=0
  ·rw[hZ0,zero_smul,mul_zero,zero_mul];exact zero_mem _
  obtain⟨j',i',hR'⟩:=Z.1.2;obtain⟨h1',h2'⟩:=hg Z.1.1 Z.1.2 ((YF H).1 Z.2);rw[QG,QF];refine QJ _ _ ?_;change e j*g Z.1.1*e i∈_;by_cases hj:j=j'
  ·by_cases hi:i=i'
   ·subst hj;subst hi;rw[hR'.1 _ h1'];refine hR.Y7 H hR' (fun h=>hZX ?_) h1';have h5:=hmax Z (Finset.mem_filter.2 ⟨hZs,hZ0⟩);exact Subtype.ext (Subtype.ext (Submodule.eq_of_le_of_finrank_le h h5).symm)
   ·rw[←hR'.ru H h1',QA,QA,H.orth _ _ (Ne.symm hi),mul_zero,mul_zero];exact zero_mem _
  ·rw[←hR'.lu H h1',←QA,H.orth _ _ hj,zero_mul,zero_mul];exact zero_mem _
 have h5:e j*(c X•Q_b H g X)*e i=c X•g X.1.1:=by
  rw[QG,QF];change c X•(e j*g X.1.1*e i)=_;rw[hR.1 _ h1]
 rw[h5]at h3;have h6:c X•g X.1.1∈rd X.1.1:=by rw[eq_neg_of_add_eq_zero_left h3];exact neg_mem h4
 exact h2 ((Submodule.smul_mem_iff _ hX0).1 h6)
noncomputable def L4 [FiniteDimensional K A](H:RH K e){g:Submodule K A→ A}
  (hg:Gen e g):Module.Basis {s:Q_S H // s≠0} K A:=Module.Basis.mk (Z1 H hg) (ZA H hg)
theorem PS [FiniteDimensional K A](H:RH K e){g:Submodule K A→ A}
  (hg:Gen e g)(s:{s:Q_S H // s≠0}):L4 H hg s=g s.1.1:=by
 rw[L4,Module.Basis.mk_apply];rfl
def JR [FiniteDimensional K A](H:RH K e)(g:Submodule K A→ A):Prop :=∀s t:Q_S H,s≠0→ t≠0 → (s*t≠0→ ∃c:K,c≠0∧g s.1*g t.1=c•g (s*t).1) ∧(s*t=0→ g s.1*g t.1=0)
theorem UH [FiniteDimensional K A](H:RH K e){g:Submodule K A→ A}(hg:Gen e g)
  (hm:JR H g){W:Q_S H}(hW:W≠0):∃f:A →ₗ[K] K,f (g W.1)=1 ∧(∀y∈rd W.1,f y=0) ∧(∀U:Q_S H,U≠0→ (∀G,W≠G*U)→ ∀a,f (a*g U.1)=0) ∧(∀U:Q_S H,U≠0→ (∀G,W≠U*G)→ ∀a,f (g U.1*a)=0):=by
 classical
 let B:=L4 H hg;have hB:∀s,B s=g s.1.1:=PS H hg;have hf:∀V:Q_S H,V≠0→ W≠V→ B.coord ⟨W,hW⟩ (g V.1)=0:=by
  intro V hV hne
  have:=hB ⟨V,hV⟩
  rw[←this,Module.Basis.coord_apply,Module.Basis.repr_self];exact Finsupp.single_eq_of_ne fun h=>hne (congrArg Subtype.val h)
 have hz:∀(j i:Fin n) (Y:Submodule K A),Q8 e j i Y→ ¬W.1≤ Y→ ∀y∈Y,B.coord ⟨W,hW⟩ y=0:=by
  intro j i Y hY hn y hy;have h1:=TW H hg _ j i Y hY (Nat.lt_succ_self _) hy;have h2:Q4 K (Q_b H g '' {s|s.1.1≤ Y})≤ Q2 (B.coord ⟨W,hW⟩):=by
   rw[Submodule.span_le];rintro _ ⟨s,hs,rfl⟩;exact hf s.1 s.2 fun h=>hn (h▸hs)
  exact h2 h1
 have hW0:=(YF H).1 hW;obtain⟨j,i,hR⟩:=W.2;refine⟨B.coord ⟨W,hW⟩,?_,?_,?_,?_⟩
 ·have:=hB ⟨W,hW⟩
  rw[←this,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_same]
 ·have h1:radK K A*W.1≤ Q2 (B.coord ⟨W,hW⟩):=by
   intro y hy;have hy':y=∑ l,e l*y:=by rw[←Finset.sum_mul,H.sum,one_mul]
   rw[hy'];refine Submodule.sum_mem _ fun l _=>?_;refine hz l i _ ((Q8.cor H l l).J0 H hR (radK K A)) (fun h=>hW0 (nak ?_)) _ ?_
   ·exact h.trans ((mul_le_mul' (Submodule.mul_le.2 fun x _ y hy=>JJ hy) le_rfl).trans
     le_sup_left)
   ·rw[QA];exact QD (show e l*e l*e l=e l by rw[H.id,H.id]) hy
  have h2:W.1*radK K A≤ Q2 (B.coord ⟨W,hW⟩):=by
   intro y hy;have hy':y=∑ l,y*e l:=by rw[←Finset.mul_sum,H.sum,mul_one]
   rw[hy'];refine Submodule.sum_mem _ fun l _=>?_;refine hz j l _ (hR.J0 H (Q8.cor H l l) (radK K A)) (fun h=>hW0 (nak ?_)) _ ?_
   ·rw[QA]at h;exact h.trans ((mul_le_mul' le_rfl (Submodule.mul_le.2 fun x hx y _=>JA hx)).trans
     le_sup_right)
   ·exact QD hy (show e l*e l*e l=e l by rw[H.id,H.id])
  exact fun y hy=>(sup_le h1 h2) hy
 ·intro U hU hne a;have h1:(B.coord ⟨W,hW⟩).comp (Q7 K (g U.1))=0:=by
   refine B.ext fun s=>?_;rw[QN,LinearMap.mulRight_apply,hB,LinearMap.zero_apply];by_cases h0:s.1*U=0
   ·rw[(hm s.1 U s.2 hU).2 h0,map_zero]
   ·obtain⟨c,_,h2⟩:=(hm s.1 U s.2 hU).1 h0;rw[h2,map_smul,hf _ h0 (hne _),smul_zero]
  exact LinearMap.congr_fun h1 a
 ·intro U hU hne a;have h1:(B.coord ⟨W,hW⟩).comp (Q6 K (g U.1))=0:=by
   refine B.ext fun s=>?_;rw[QN,LinearMap.mulLeft_apply,hB,LinearMap.zero_apply];by_cases h0:U*s.1=0
   ·rw[(hm U s.1 hU s.2).2 h0,map_zero]
   ·obtain⟨c,_,h2⟩:=(hm U s.1 hU s.2).1 h0;rw[h2,map_smul,hf _ h0 (hne _),smul_zero]
  exact LinearMap.congr_fun h1 a
theorem ZC [FiniteDimensional K A](H:RH K e){E a b:Q_S H}(hE:¬(YA H).N E)
  (h1:E*a=a)(h2:E*b=b)(ha:a≠0)(hb:b≠0){j i j' i':Fin n}
  (hRa:Q8 e j i a.1)(hRb:Q8 e j' i' b.1):j=j':=by
 have hE':¬∀i,E.1≠Cor K e i i:=hE;push Not at hE';obtain⟨k,hk⟩:=hE';have hRE:Q8 e k k E.1:=hk▸Q8.cor H k k;have h3:=Y4 H (h1.symm▸ha:E*a≠0);have h4:=Y4 H (h2.symm▸hb:E*b≠0);rw[←JI H hRE hRa (h3.2▸(YF H).1 (h1.symm▸ha)),←JI H hRE hRb (h4.2▸(YF H).1 (h2.symm▸hb))]
theorem ZD [FiniteDimensional K A](H:RH K e){E a b:Q_S H}(hE:¬(YA H).N E)
  (h1:a*E=a)(h2:b*E=b)(ha:a≠0)(hb:b≠0){j i j' i':Fin n}
  (hRa:Q8 e j i a.1)(hRb:Q8 e j' i' b.1):i=i':=by
 have hE':¬∀i,E.1≠Cor K e i i:=hE;push Not at hE';obtain⟨k,hk⟩:=hE';have hRE:Q8 e k k E.1:=hk▸Q8.cor H k k;have h3:=Y4 H (h1.symm▸ha:a*E≠0);have h4:=Y4 H (h2.symm▸hb:b*E≠0);rw[JI H hRa hRE (h3.2▸(YF H).1 (h1.symm▸ha)),JI H hRb hRE (h4.2▸(YF H).1 (h2.symm▸hb))]
theorem PD [FiniteDimensional K A](H:RH K e){g:Submodule K A→ A}(hg:Gen e g)
  (hs:JR H g):∃L:ℕ,∀(m:ℕ)(ρ:ℕ→ Q_S H),(∀i,1≤ i→ i≤ m→ (YA H).N (ρ i)) → (∀i,1≤ i→ i < m→ Ray.Cd i (ρ i) (ρ (i+1))∧(YA H).Jn i (ρ i) (ρ (i+1))) → m≤ L:=by
 classical
 obtain⟨L,hL⟩:=VE (K:=K) H.rep;refine⟨2*L+2,fun m ρ hN hC=>?_⟩;by_contra hn;have h0:∀l,1≤ l→ l≤ m→ ρ l≠0:=by
  intro l h1 h2 h3;by_cases h4:l < m
  ·have h5:=(hC l h1 h4).1;rcases Nat.even_or_odd l with h6|h6
   ·exact(h5.2 h6 0).1 (by rw[h3,zero_mul])
   ·exact(h5.1 h6 0).1 (by rw[h3,mul_zero])
  ·obtain⟨l,rfl⟩:∃l',l=l'+1:=⟨l - 1,by omega⟩
   have h5:=(hC l (by omega) (by omega)).1
   rcases Nat.even_or_odd l with h6|h6
   ·exact(h5.2 h6 0).2 (by rw[h3,zero_mul])
   ·exact(h5.1 h6 0).2 (by rw[h3,mul_zero])
 choose cd dm hR using fun l=>(ρ l).2;have hodd:∀l,1≤ l→ l < m→ Odd l→ cd l=cd (l+1):=by
  intro l h1 h2 h3;obtain⟨E,hE,h4,h5⟩:=(hC l h1 h2).2.1 h3;exact ZC H hE h4 h5 (h0 l h1 h2.le) (h0 (l+1) (by omega) h2) (hR l) (hR (l+1))
 have heven:∀l,1≤ l→ l < m→ Even l→ dm l=dm (l+1):=by
  intro l h1 h2 h3;obtain⟨E,hE,h4,h5⟩:=(hC l h1 h2).2.2 h3;exact ZD H hE h4 h5 (h0 l h1 h2.le) (h0 (l+1) (by omega) h2) (hR l) (hR (l+1))
 let G:ℕ→ A:=fun l=>if 1≤ l∧l≤ m then g (ρ l).1 else 0
 have hG1:∀l,1≤ l→ l≤ m→ G l=g (ρ l).1:=fun l h1 h2=>if_pos ⟨h1,h2⟩;have hG0:∀l,¬(1≤ l∧l≤ m)→ G l=0:=fun l h=>if_neg h;have hgm:∀l,1≤ l→ l≤ m→ g (ρ l).1∈(ρ l).1:=fun l h1 h2 =>
  (hg _ (ρ l).2 ((YF H).1 (h0 l h1 h2))).1
 have hGJ:∀l,G l∈QZ A:=by
  intro l;by_cases h:1≤ l∧l≤ m
  ·rw[hG1 l h.1 h.2];exact((hR l).cases H).resolve_right (fun h'=>hN l h.1 h.2 _ h'.2) (hgm l h.1 h.2)
  ·rw[hG0 l h];exact zero_mem _
 have hGl:∀l c,(1≤ l→ l≤ m→ c=cd l)→ e c*G l=G l:=by
  intro l c hc;by_cases h:1≤ l∧l≤ m
  ·rw[hG1 l h.1 h.2,hc h.1 h.2,(hR l).lu H (hgm l h.1 h.2)]
  ·rw[hG0 l h,mul_zero]
 have hGr:∀l c,(1≤ l→ l≤ m→ c=dm l)→ G l*e c=G l:=by
  intro l c hc;by_cases h:1≤ l∧l≤ m
  ·rw[hG1 l h.1 h.2,hc h.1 h.2,(hR l).ru H (hgm l h.1 h.2)]
  ·rw[hG0 l h,zero_mul]
 let X:ℕ→ Fin n:=fun i=>if 2*i+1≤ m then dm (2*i+1) else dm (2*i)
 have key:=hL (L+1) (fun i=>e (X i)) (fun i=>e (cd (2*i+1)))
  (fun i=>G (2*i+1)) (fun i=>G (2*i))
  (fun i=>⟨H.id _,H.ne _,H.loc _⟩) (fun i=>⟨H.id _,H.loc _⟩)
  (fun i=>⟨hGJ _,hGl _ _ fun _ _=>rfl,hGr _ _ fun _ h=>if_pos h⟩)
  (fun i=>⟨hGJ _,hGl _ _ fun _ h=>hodd (2*i+1) (by omega) (by omega) ⟨i,rfl⟩,hGr _ _ fun h1 h2=>by
    by_cases h:2*i+1≤ m
    ·rw[show X i=dm (2*i+1)from if_pos h];exact(heven (2*i) h1 (by omega) (even_two_mul i)).symm
    ·exact if_neg h⟩) ?_ ?_
 ·omega
 ·intro i hi j₁ hj₁ j₂ hj₂ a b h;obtain⟨f,f1,f2,f3,f4⟩:=UH H hg hs (h0 (2*i+1) (by omega) (by omega))
  have h':=congrArg f h;have e1:f (a*G (2*i))=0:=by
   by_cases h1:1≤ 2*i
   ·rw[hG1 _ h1 (by omega)]
    exact f3 _ (h0 _ h1 (by omega)) (fun U=>((hC (2*i) h1 (by omega)).1.2
     (even_two_mul i) U).2) a
   ·rw[hG0 _ fun h=>h1 h.1,mul_zero,map_zero]
  have e2:f (G (2*(i+1))*b)=0:=by
   rw[hG1 _ (by omega) (by omega)]
   exact f4 _ (h0 _ (by omega) (by omega)) (fun U=>((hC (2*i+1) (by omega) (by omega)).1.1
    ⟨i,rfl⟩ U).1) b
  rw[map_add,map_add,map_add,e1,e2,hG1 _ (by omega) (by omega),f1,f2 _ (QH (QD hj₁ (hgm _ (by omega) (by omega)))),f2 _ (QK (QD (hgm _ (by omega) (by omega)) hj₂))]at h'
  simp at h'
 ·intro i hi j₁ hj₁ j₂ hj₂ a b h;obtain⟨f,f1,f2,f3,f4⟩:=UH H hg hs (h0 (2*(i+1)) (by omega) (by omega))
  have h':=congrArg f h;have e1:f (a*G (2*(i+1)+1))=0:=by
   rw[hG1 _ (by omega) (by omega)]
   exact f3 _ (h0 _ (by omega) (by omega)) (fun U=>((hC (2*(i+1)) (by omega)
    (by omega)).1.2 (even_two_mul _) U).1) a
  have e2:f (G (2*i+1)*b)=0:=by
   rw[hG1 _ (by omega) (by omega)]
   exact f4 _ (h0 _ (by omega) (by omega)) (fun U=>((hC (2*i+1) (by omega) (by omega)).1.1
    ⟨i,rfl⟩ U).2) b
  rw[map_add,map_add,map_add,e1,e2,hG1 _ (by omega) (by omega),f1,f2 _ (QH (QD hj₁ (hgm _ (by omega) (by omega)))),f2 _ (QK (QD (hgm _ (by omega) (by omega)) hj₂))]at h'
  simp at h'
theorem PE [FiniteDimensional K A](H:RH K e):∃(d:Q_S H→ ℕ)(D:ℕ),(∀U,d U < D)∧∀U V,(YA H).N U→ (YA H).N V→ U*V≠0 → d U < d (U*V)∧d V < d (U*V):=by
 classical
 obtain⟨m,hm⟩:=KJ K (A:=A);let P:Q_S H→ ℕ→ Prop:=fun U k=>∀w∈U.1,w∈QZ A ^ k;have hJ:∀U:Q_S H,(YA H).N U→ U.1≤ radK K A:=by
  intro U hU;obtain⟨j,i,hR⟩:=U.2;exact(hR.cases H).resolve_right fun h=>hU _ h.2
 have hs:∀U,P U (Nat.findGreatest (P U) m):=fun U =>
  Nat.findGreatest_spec (m:=0) (Nat.zero_le _) fun w _=>by rw[Submodule.pow_zero,Ideal.one_eq_top];exact QR
 have hle:∀U,Nat.findGreatest (P U) m≤ m:=fun U=>Nat.findGreatest_le m;have hlt:∀U:Q_S H,U≠0→ Nat.findGreatest (P U) m < m:=by
  intro U hU;refine lt_of_le_of_ne (hle U) fun h=>(YF H).1 hU ((Submodule.eq_bot_iff _).2 fun w hw=>?_)
  have:=hs U w hw
  rw[h]at this;exact hm w this
 refine⟨fun U=>Nat.findGreatest (P U) m,m+1,fun U=>Nat.lt_succ_of_le (hle U),fun U V hU hV h0=>?_⟩;obtain⟨-,h1⟩:=Y4 H h0;constructor
 ·refine Nat.lt_of_succ_le (Nat.le_findGreatest (hlt U (QB h0)) fun w hw=>?_);rw[h1]at hw;have h2:U.1*V.1≤ (QZ A ^ (Nat.findGreatest (P U) m+1)).restrictScalars K :=Submodule.mul_le.2 fun x hx y hy=>by
    change x*y∈QZ A ^ (Nat.findGreatest (P U) m+1);rw[Submodule.pow_succ];exact QS (hs U x hx) (hJ V hV hy)
  exact h2 hw
 ·refine Nat.lt_of_succ_le (Nat.le_findGreatest (hlt V (QC h0)) fun w hw=>?_);rw[h1]at hw;have h2:U.1*V.1≤ (QZ A ^ (Nat.findGreatest (P V) m+1)).restrictScalars K :=Submodule.mul_le.2 fun x hx y hy=>by
    change x*y∈QZ A ^ (Nat.findGreatest (P V) m+1);rw[Ideal.IsTwoSided.pow_succ];exact QS (hJ U hU hx) (hs V y hy)
  exact h2 hw
structure KD (K:Type){A P:Type} [Field K] [Ring A] [Algebra K A] [SemigroupWithZero P]
  (b:P→ A):Prop where
 mul:∀s t,b s*b t=b (s*t)
 zero:b 0=0
 li:LinearIndependent K fun s:{s:P // s≠0}=>b s
 sp:⊤≤ Q4 K (Set.range fun s:{s:P // s≠0}=>b s)
 cl:∀x y z:P,x*y=x*z→ x*y≠0→ y=z
 cr:∀x y z:P,y*x=z*x→ y*x≠0→ y=z
theorem PN [FiniteDimensional K A](H:RH K e){g:Submodule K A→ A}(hg:Gen e g)
  (hs:JR H g):∃b:Q_S H→ A,KD K b:=by
 classical
 let R:=YA H;have hc0:∀s t:Q_S H,∃c:Kˣ,s*t≠0→ g s.1*g t.1=(c:K)•g (s*t).1:=by
  intro s t;by_cases h:s*t≠0
  ·obtain⟨c,h1,h2⟩:=(hs s t (QB h) (QC h)).1 h;exact⟨Units.mk0 c h1,fun _=>h2⟩
  ·exact⟨1,fun h'=>absurd h' h⟩
 choose c hc using hc0;have hg0:∀s:Q_S H,s≠0→ g s.1≠0:=fun s h h1 =>
  (hg s.1 s.2 ((YF H).1 h)).2 (h1▸zero_mem _)
 have hco:∀a b d:Q_S H,a*b*d≠0→ c a b*c (a*b) d=c b d*c a (b*d):=by
  intro a b d h;have h':a*(b*d)≠0:=by rwa [←QA]
  have h1:(g a.1*g b.1)*g d.1=((c a b:K)*c (a*b) d)•g (a*b*d).1:=by rw[hc a b (QB h),QF,hc _ _ h,smul_smul]
  have h2:g a.1*(g b.1*g d.1)=((c b d:K)*c a (b*d))•g (a*b*d).1:=by rw[hc b d (QC h'),QG,hc _ _ h',smul_smul,QA a]
  rw[QA,h2]at h1;exact Units.ext (smul_left_injective K (hg0 _ h) h1).symm
 obtain⟨d,D,hD,hd⟩:=PE H;obtain⟨L,hL⟩:=PD H hg hs;obtain⟨f,hf⟩:=Ray.trivialize (R:=R) (c:=c) (d:=d) (V:=fun s=>s≠0) hD hd
  (fun s t h1 _=>⟨QB h1,QC h1⟩)
  (fun s t u _ _ _ h1=>hco s t u h1)
  ⟨L,fun m ρ hT=>hL m ρ (fun i h1 h2=>(hT.2.1 i h1 h2).1)
   (fun i h1 h2=>hT.2.2.1 i h1 h2)⟩
  (by
   rintro⟨ρ,hρ⟩;have h1:=hL (L+1) ρ (fun i h1 _=>(hρ i h1).1) (fun i h1 _=>(hρ i h1).2.2);omega)
 let F:Q_S H→ Kˣ:=fun s=>if R.N s then f s else c s s
 have hF:∀s t:Q_S H,s*t≠0→ c s t*F (s*t)=F s*F t:=by
  intro s t h;by_cases h1:R.N s
  ·by_cases h2:R.N t
   ·have h3:=hf s t h1 h2 h h;rw[show F s=f s from if_pos h1,show F t=f t from if_pos h2,show F (s*t)=f (s*t)from if_pos (R.N_mul h1 h2 h)];unfold Ray.Df at h3;rw[mul_right_comm,mul_right_comm _ (f s)⁻¹,mul_inv_eq_one,mul_inv_eq_iff_eq_mul]at h3;rw[h3,mul_comm]
   ·have h3:=R.mul_id h2 h;have h4:t*t=t:=R.mul_id h2 (QC (a:=s) (by rw[←QA,h3];exact h))
    have h5:=hco s t t (by rw[h3];exact h)
    rw[h3,h4,mul_right_cancel_iff]at h5;rw[h3,h5,show F t=c t t from if_neg h2,mul_comm]
  ·have h3:=R.id_mul h1 h;have h4:s*s=s:=R.id_mul h1 (QB (b:=t) (by rw[QA,h3];exact h))
   have h5:=hco s s t (by rw[h4];exact h)
   rw[h3,h4,mul_left_inj]at h5;rw[h3,←h5,show F s=c s s from if_neg h1]
 have:Fintype {s:Q_S H // s≠0}:=Fintype.ofFinite _
 let B:=(L4 H hg).unitsSMul fun s=>(F s.1)⁻¹;have hB:∀s,B s=((F s.1)⁻¹:Kˣ)•g s.1.1:=fun s=>by rw[Module.Basis.unitsSMul_apply,PS]
 have hmul:∀s t:{s:Q_S H // s≠0},(∀h:s.1*t.1≠0,B s*B t=B ⟨s.1*t.1,h⟩)∧(s.1*t.1=0→ B s*B t=0):=by
  intro s t;constructor
  ·intro h;rw[hB,hB,hB,smul_mul_smul_comm,hc _ _ h,←Units.smul_def,smul_smul];congr 1
   have:=hF s.1 t.1 h
   rw[←mul_inv,←this,mul_inv,mul_right_comm,inv_mul_cancel,one_mul]
  ·intro h;rw[hB,hB,smul_mul_smul_comm,(hs s.1 t.1 s.2 t.2).2 h,smul_zero]
 have hb1:∀s:{s:Q_S H // s≠0},(if h:s.1≠0 then B ⟨s.1,h⟩ else 0)=B s :=fun s=>dif_pos s.2
 refine⟨fun s=>if h:s≠0 then B ⟨s,h⟩ else 0,?_,dif_neg (not_not.2 rfl),?_,?_,fun x y z=>R.YH,fun x y z=>R.YE⟩
 ·intro s t
  beta_reduce
  by_cases h1:s=0
  ·rw[dif_neg (not_not.2 h1),zero_mul,dif_neg (by rw[h1,zero_mul];exact not_not.2 rfl)]
  by_cases h2:t=0
  ·rw[dif_neg (not_not.2 h2),mul_zero,dif_neg (by rw[h2,mul_zero];exact not_not.2 rfl)]
  rw[dif_pos h1,dif_pos h2];by_cases h:s*t=0
  ·rw[dif_neg (not_not.2 h)];exact(hmul ⟨s,h1⟩ ⟨t,h2⟩).2 h
  ·rw[dif_pos h];exact(hmul ⟨s,h1⟩ ⟨t,h2⟩).1 h
 ·simp only[hb1];exact B.linearIndependent
 ·simp only[hb1];exact B.span_eq.ge
theorem XI [FiniteDimensional K A](H:RH K e){g:Submodule K A→ A}(hg:Gen e g)
  (hs:JR H g):NO K A:=by
 classical
 obtain⟨b,hb⟩:=PN H hg hs
 have:Fintype {s:Q_S H // s≠0}:=Fintype.ofFinite _
 let E:=Fintype.equivFin {s:Q_S H // s≠0};let B:=(Module.Basis.mk hb.li hb.sp).reindex E;have hB:∀i,B i=b (E.symm i).1:=fun i=>by rw[Module.Basis.reindex_apply,Module.Basis.mk_apply]
 refine⟨_,B,B.linearIndependent,B.span_eq,fun i j=>?_⟩;rw[hB,hB,hb.mul];by_cases h:(E.symm i).1*(E.symm j).1=0
 ·exact Or.inl (by rw[h,hb.zero])
 ·exact Or.inr ⟨E ⟨_,h⟩,by rw[hB,Equiv.symm_apply_apply]⟩
end Rays
namespace Ray
section Interface
variable {S:Type} [SemigroupWithZero S]
def LD (b a:S):Prop:=∃g,a=b*g
def RD (b a:S):Prop:=∃g,a=g*b
def Cdm (R:Ray S)(a b:S):Prop:=∃e,¬R.N e∧e*a=a∧e*b=b
def Dmn (R:Ray S)(a b:S):Prop:=∃e,¬R.N e∧a*e=a∧b*e=b
structure YI (R:Ray S)(V:S→ Prop):Prop where
 V0:∀a,V a→ a≠0
 Vf:∀a b,V (a*b)→ V a∧V b
 Vz:∀a b,a≠0→ b≠0→ ¬V a→ ¬V b→ a=b
 Vs:∀a b,a≠0→ ¬V a→ R.N b→ a*b=0∧b*a=0
 len:∃(d:S→ ℕ) (D:ℕ),(∀a,d a < D) ∧∀a b,R.N a→ R.N b→ a*b≠0→ d a < d (a*b)∧d b < d (a*b)
 gen:∀e,¬R.N e→ (∃r,R.N r∧r≠0∧e*r=r∧r*e=r ∧∀u,u≠0→ R.N u→ e*u=u→ u*e=u→ u=r∨(LD r u∧RD r u)) ∨
   ∀u,u≠0→ e*u=u→ u*e=u→ u=e
 one:∀e f,¬R.N e→ ¬R.N f → (∀a b,a≠0→ b≠0→ f*a=a→ a*e=a→ f*b=b→ b*e=b→ LD a b∨LD b a) ∨
  (∀a b,a≠0→ b≠0→ f*a=a→ a*e=a→ f*b=b→ b*e=b→ RD a b∨RD b a)
 noloop:∀a,R.Q9 a→ ∀e,¬R.N e→ e*a=a→ a*e≠a
structure Ex (R:Ray S)(V:S→ Prop):Prop where
 D31:∀a b c r,R.N r→ V (r*a)→ V (r*b)→ V (r*c)→ ¬LD a b→ ¬LD b a→ ¬LD a c→ ¬LD c a → ¬LD b c→ ¬LD c b→ False
 D22:∀a b c d,V (c*a)→ V (c*b)→ V (d*a)→ V (d*b)→ ¬LD a b→ ¬LD b a → ¬RD c d→ ¬RD d c→ False
 D5i:∀a b θ c d,V (θ*a)→ V (θ*b)→ V c→ V d→ Cdm R θ c→ Cdm R θ d→ ¬LD a b→ ¬LD b a → ¬LD c (θ*a)→ ¬LD c (θ*b)→ ¬LD d (θ*a)→ ¬LD d (θ*b)→ ¬LD c d→ ¬LD d c → ¬LD θ c→ ¬LD θ d→ False
 D5ii:∀a b θ c d,R.N a→ R.N d→ V (b*a)→ V (d*θ*a)→ V (d*c)→ ¬RD b (d*θ)→ ¬RD θ b → ¬LD c (θ*a)→ ¬LD θ c→ False
 D5iii:∀a b θ c d,V (c*θ*a)→ V (c*θ*b)→ V (d*θ*a)→ V (d*θ*b)→ ¬LD a b→ ¬LD b a → ¬RD c d→ ¬RD d c→ False
 D5iv:∀a b θ c d,R.N d→ V (d*θ*a)→ V (d*θ*b)→ V (d*c)→ ¬LD a b→ ¬LD b a → ¬LD c (θ*a)→ ¬LD c (θ*b)→ ¬LD θ c→ False
 E7a:∀b₁ p q b₀ a₁ s g,R.N q→ R.N b₀→ V b₁→ V (p*q*b₀)→ V a₁→ V s→ V g→ Cdm R b₁ p→ Cdm R p a₁→ Dmn R a₁ s → Cdm R s g→ ¬LD b₁ (p*q*b₀)→ ¬LD b₁ a₁→ ¬LD p b₁→ ¬LD p a₁→ ¬LD a₁ b₁→ ¬LD a₁ (p*q*b₀) → ¬RD a₁ s→ ¬RD s a₁→ ¬LD s g→ ¬LD g s→ False
 E7b:∀b a₁ a₂ a₃ c₁ c₂ c₃,R.N a₂→ R.N a₃→ R.N c₁→ R.N c₂→ R.N c₃→ V (c₃*c₂*c₁*b)→ V (c₃*c₂*c₁*a₁*a₂*a₃) → ¬LD b (a₁*a₂*a₃)→ ¬LD a₁ b→ False
 E7c:∀d p q f m s g,R.N d→ V (d*p*q)→ V f→ V (d*m)→ V s→ V g→ Dmn R q f→ Dmn R m s→ Cdm R s g → ¬RD f (d*p*q)→ ¬RD q f→ ¬LD p m→ ¬LD m (p*q)→ ¬RD m s→ ¬RD s (d*m) → ¬LD s g→ ¬LD g s→ False
 E6:∀b₁ b₂ a₁ a₂ c₁ c₂,R.N b₂→ R.N a₂→ R.N c₁→ R.N c₂→ V (c₂*c₁*b₁*b₂)→ V (c₂*c₁*a₁*a₂)→ ¬LD b₁ (a₁*a₂) → ¬LD a₁ (b₁*b₂)→ False
 E7d:∀b a₁ a₂ a₃ c₁ c₂ g,R.N a₂→ R.N a₃→ R.N c₁→ R.N c₂→ V (c₂*c₁*b)→ V (c₂*c₁*a₁*a₂*a₃) → V g→ Cdm R c₂ g→ ¬LD b (a₁*a₂*a₃)→ ¬LD a₁ b→ ¬LD g (c₂*c₁*b)→ ¬LD g (c₂*c₁*a₁*a₂*a₃) → ¬LD c₂ g→ False
 E6b:∀a₁ a₂ c₁ c₂ b s,R.N a₂→ R.N c₁→ R.N c₂→ R.N s→ V (c₂*c₁*a₁*a₂)→ V (c₂*c₁*b)→ V s → Dmn R b s→ ¬LD b (a₁*a₂)→ ¬LD a₁ b→ ¬RD s (c₂*c₁*b)→ ¬RD b s→ False
 Sq:∀f g h k m₁ m₂ n₁ n₂,R.N m₂→ R.N n₂→ h*f=k*g→ V (h*f)→ V (m₂*m₁*f)→ V (k*n₁*n₂) → ¬RD f g→ ¬RD g (m₂*m₁*f)→ ¬RD h (m₂*m₁)→ ¬RD m₁ h → ¬LD h (k*n₁*n₂)→ ¬LD k h→ ¬LD g (n₁*n₂)→ ¬LD n₁ g→ False
 C4:∀a b c d,V a→ V b→ V c→ V d→ Cdm R a b→ Dmn R b c→ Cdm R c d→ Dmn R d a → ¬LD a b→ ¬LD b a→ ¬RD b c→ ¬RD c b→ ¬LD c d→ ¬LD d c→ ¬RD d a→ ¬RD a d→ False
 C6:∀a b c d e f,V a→ V b→ V c→ V d→ V e→ V f → Cdm R a b→ Dmn R b c→ Cdm R c d→ Dmn R d e→ Cdm R e f→ Dmn R f a → ¬LD a b→ ¬LD b a→ ¬RD b c→ ¬RD c b→ ¬LD c d→ ¬LD d c→ ¬RD d e→ ¬RD e d → ¬LD e f→ ¬LD f e→ ¬RD f a→ ¬RD a f→ False
structure Good (R:Ray S)(V:S→ Prop):Prop where
 base:YI R V
 ex:Ex R V
 exop:Ex R.op (fun a:Sᵐᵒᵖ=>V a.unop)
end Interface
end Ray
section RayBase
variable {K A:Type} [Field K][Ring A][Algebra K A]{n:ℕ}{e:Fin n→ A}
theorem JU [FiniteDimensional K A]{W:Submodule K A}(h:W≠⊥):∃w∈W,w∉rd W:=by
 by_contra hcon;push Not at hcon;exact h (nak hcon)
theorem TA [FiniteDimensional K A](H:RH K e)(i:Fin n){a b:A}(ha:a∈Cor K e i i)
  (hb:b∈Cor K e i i):a*b=b*a:=by
 obtain⟨t,htJ,h1,h2,h3,h4⟩:=P0 H.rep (H.id i) (H.ne i) (H.loc i);obtain⟨m,hm⟩:=KJ K (A:=A);have ha':e i*a*e i=a:=ha;have key:∀k,∀b,b∈Cor K e i i→ a*b - b*a∈QZ A ^ k:=by
  intro k
  induction k with
  | zero=>intro b _;rw[Submodule.pow_zero,Ideal.one_eq_top];exact QR
  | succ k ih =>
   intro b hb;have hb':e i*b*e i=b:=hb;obtain⟨c,y,hy⟩:=h4 b;rw[hb']at hy;have h5:=ih (e i*y*e i) (show e i*(e i*y*e i)*e i=e i*y*e i by simp only[←QA,H.id];simp only[QA,H.id])
   have h6:a*t=t*a:=by have:=h3 a;rwa [ha']at this
   have h7:a*b - b*a=(a*(e i*y*e i) - e i*y*e i*a)*t:=by
    have e1:a*e i=a:=by rw[←ha',QA,H.id]
    have e2:e i*a=a:=by rw[←ha',←QA,←QA,H.id]
    rw[hy,mul_add,add_mul,QG,QF,e1,e2,add_sub_add_left_eq_sub,sub_mul,QA _ t a,←h6];simp only[QA]
   rw[h7,Submodule.pow_succ];exact QS h5 htJ
 exact sub_eq_zero.1 (hm _ (key m b hb))
theorem KA (H:RH K e)(j i:Fin n):Q8 e j i (Cor K e j i⊓radK K A) :=⟨fun w hw=>hw.1,fun x w hw=>⟨⟨((Q8.cor H j i).2 x w hw.1).1,JJ hw.2⟩,⟨((Q8.cor H j i).2 x w hw.1).2,JA (JA hw.2)⟩⟩⟩
theorem ldp [FiniteDimensional K A](H:RH K e){y x:Fin n}{a b:Submodule K A}{α:A}
  (ha:Q8 e y x a)(hb:Q8 e y x b)(hα:α∈a)(hp:∀w∈a,∃q,w=α*q*e x)
  (hba:b≤ a)(hb0:b≠⊥):∃G,Q8 e x x G∧star a G=b:=by
 classical
 let P:ℕ→ Prop:=fun m=>∃G,Q8 e x x G∧b≤ a*G∧Q0 K G=m;have hex:∃m,P m:=⟨_,Cor K e x x,Q8.cor H x x,by rwa [NZ H ha],rfl⟩
 obtain⟨G,hG,hbG,hGm⟩:=Nat.find_spec hex;have hG0:G≠⊥:=by rintro rfl;rw[Submodule.mul_bot]at hbG;exact hb0 (le_bot_iff.1 hbG)
 obtain⟨η,hη,hηr⟩:=JU hG0;have hlt:G⊓rd G < G:=lt_of_le_not_ge inf_le_left fun h=>hG0 (nak (h.trans inf_le_right));have hn:¬b≤ a*(G⊓rd G):=fun h =>
  Nat.find_min hex (hGm▸QU hlt) ⟨_,hG.JV,h,rfl⟩
 have hR:=ha.mul H hG.JV;have hr:a*(G⊓rd G)≤ rd b:=hb.Y7 H hR hn;have hr':a*(G⊓rd G)≤ b:=(hb.chain H hR).resolve_left hn;have hG':∀w∈a,∀h∈G,∃c:K,w*h - c•(α*η)∈a*(G⊓rd G):=by
  intro w hw h hh;obtain⟨q,rfl⟩:=hp w hw;have h1:=(hG.2 q h hh).1;have h2:α*q*e x*h=α*(e x*q*h):=by
   conv_lhs=>rw[←ha.ru H hα,QA _ (e x) h,hG.lu H hh]
   simp only[QA]
  obtain⟨c,hc⟩:=hG.J1 H hη hηr h1;refine⟨c,?_⟩;rw[h2,←QG,←mul_sub];exact QD hα ⟨sub_mem h1 (G.smul_mem c hη),hc⟩
 have hsub:∀w∈a*G,∃c:K,w - c•(α*η)∈a*(G⊓rd G):=by
  intro w hw;refine Submodule.mul_induction_on hw (fun u hu v hv=>hG' u hu v hv) ?_;rintro u v ⟨c,hc⟩ ⟨c',hc'⟩;refine⟨c+c',?_⟩;rw[add_smul,add_sub_add_comm];exact add_mem hc hc'
 obtain⟨w,hw,hwr⟩:=JU hb0;obtain⟨c,hc⟩:=hsub w (hbG hw);have hc0:c≠0:=by
  rintro rfl;rw[zero_smul,sub_zero]at hc;exact hwr (hr hc)
 have hαη:α*η∈b:=by
  have:c•(α*η)∈b:=by
   have:=sub_mem hw (hr' hc)
   rwa [sub_sub_cancel]at this
  exact(Submodule.smul_mem_iff b hc0).1 this
 have hle:a*G≤ b:=by
  intro w hw;obtain⟨c,hc⟩:=hsub w hw
  have:=add_mem (hr' hc) (b.smul_mem c hαη)
  rwa [sub_add_cancel]at this
 have heq:a*G=b:=le_antisymm hle hbG;refine⟨G,hG,?_⟩;rw[JM,heq];rw[heq];have h1:a*radK K A*G≤ a*(G⊓rd G):=by
  rw[QA,Submodule.mul_le];intro w hw m hm;refine Submodule.mul_induction_on hm (fun j hj h hh=>?_) fun u v hu hv=>?_
  ·have:w*(j*h)=w*(e x*j*h):=by
    conv_lhs=>rw[←ha.ru H hw]
    simp only[QA]
   rw[this];exact QD hw ⟨(hG.2 j h hh).1,QH (QD (JJ hj) hh)⟩
  ·rw[mul_add];exact add_mem hu hv
 exact lt_of_le_not_ge (h1.trans hr') fun h=>hn (h.trans h1)
theorem rdp [FiniteDimensional K A](H:RH K e){y x:Fin n}{a b:Submodule K A}{α:A}
  (ha:Q8 e y x a)(hb:Q8 e y x b)(hα:α∈a)(hp:∀w∈a,∃q,w=e y*q*α)
  (hba:b≤ a)(hb0:b≠⊥):∃G,Q8 e y y G∧star G a=b:=by
 classical
 let P:ℕ→ Prop:=fun m=>∃G,Q8 e y y G∧b≤ G*a∧Q0 K G=m;have hex:∃m,P m:=⟨_,Cor K e y y,Q8.cor H y y,by rwa [NY H ha],rfl⟩
 obtain⟨G,hG,hbG,hGm⟩:=Nat.find_spec hex;have hG0:G≠⊥:=by rintro rfl;rw[Submodule.bot_mul]at hbG;exact hb0 (le_bot_iff.1 hbG)
 obtain⟨η,hη,hηr⟩:=JU hG0;have hlt:G⊓rd G < G:=lt_of_le_not_ge inf_le_left fun h=>hG0 (nak (h.trans inf_le_right));have hn:¬b≤ (G⊓rd G)*a:=fun h =>
  Nat.find_min hex (hGm▸QU hlt) ⟨_,hG.JV,h,rfl⟩
 have hR:=hG.JV.mul H ha;have hr:(G⊓rd G)*a≤ rd b:=hb.Y7 H hR hn;have hr':(G⊓rd G)*a≤ b:=(hb.chain H hR).resolve_left hn;have hG':∀h∈G,∀w∈a,∃c:K,h*w - c•(η*α)∈(G⊓rd G)*a:=by
  intro h hh w hw;obtain⟨q,rfl⟩:=hp w hw;have h1:=(hG.2 q h hh).2;have h2:h*(e y*q*α)=(h*q*e y)*α:=by
   conv_lhs=>rw[←QA,←QA,hG.ru H hh]
   rw[QA _ (e y),ha.lu H hα]
  obtain⟨c,hc⟩:=hG.J1 H hη hηr h1;refine⟨c,?_⟩;rw[h2,←QF,←sub_mul];exact QD ⟨sub_mem h1 (G.smul_mem c hη),hc⟩ hα
 have hsub:∀w∈G*a,∃c:K,w - c•(η*α)∈(G⊓rd G)*a:=by
  intro w hw;refine Submodule.mul_induction_on hw (fun u hu v hv=>hG' u hu v hv) ?_;rintro u v ⟨c,hc⟩ ⟨c',hc'⟩;refine⟨c+c',?_⟩;rw[add_smul,add_sub_add_comm];exact add_mem hc hc'
 obtain⟨w,hw,hwr⟩:=JU hb0;obtain⟨c,hc⟩:=hsub w (hbG hw);have hc0:c≠0:=by
  rintro rfl;rw[zero_smul,sub_zero]at hc;exact hwr (hr hc)
 have hαη:η*α∈b:=by
  have:c•(η*α)∈b:=by
   have:=sub_mem hw (hr' hc)
   rwa [sub_sub_cancel]at this
  exact(Submodule.smul_mem_iff b hc0).1 this
 have hle:G*a≤ b:=by
  intro w hw;obtain⟨c,hc⟩:=hsub w hw
  have:=add_mem (hr' hc) (b.smul_mem c hαη)
  rwa [sub_add_cancel]at this
 have heq:G*a=b:=le_antisymm hle hbG;refine⟨G,hG,?_⟩;rw[JM,heq];rw[heq];have h1:G*radK K A*a≤ (G⊓rd G)*a:=by
  rw[Submodule.mul_le];intro m hm w hw;refine Submodule.mul_induction_on hm (fun h hh j hj=>?_) fun u v hu hv=>?_
  ·have:h*j*w=h*j*e y*w:=by rw[QA _ (e y),ha.lu H hw]
   rw[this];exact QD ⟨(hG.2 j h hh).2,by rw[QA];exact QK (QD hh (JA hj))⟩ hw
  ·rw[add_mul];exact add_mem hu hv
 exact lt_of_le_not_ge (h1.trans hr') fun h=>hn (h.trans h1)
theorem N4 [FiniteDimensional K A] (H : RH K e) {y x : Fin n} {p : A}
    (hp0 : p ∈ Cor K e y x) (hp : ∀ w ∈ Cor K e y x, ∃ q, w = p * q * e x) {b : Submodule K A}
    (hb : Q8 e y x b) {β : A} (hβ : β ∈ b) (hβr : β ∉ rd b) : ∀ w ∈ b, ∃ q, w = β * q * e x := by
  have hpr : p * e x = p := (Q8.cor H y x).ru H hp0;let Y : Submodule K A := Q3
    ((Q6 K β).comp (Q7 K (e x)))
  have hY : ∀ w, w ∈ Y ↔ ∃ q, w = β * q * e x := fun w =>
    ⟨fun ⟨q, hq⟩ => ⟨q, by rw [← hq]; simp [QA]⟩,fun ⟨q, hq⟩ => ⟨q, by rw [hq]; simp [QA]⟩⟩
  obtain ⟨u, hu⟩ := hp β (hb.J9 hβ);have hu' : β = p * (e x * u * e x) := by
    rw [hu]; conv_lhs => rw [← hpr]
    simp only [QA]
  have hYr : Q8 e y x Y := by
    refine Q8.mk' (fun w hw => ?_) (fun w hw => ?_) (fun a w hw => ?_) (fun a w hw => ?_)
    · obtain ⟨q, rfl⟩ := (hY w).1 hw
      rw [← QA, ← QA, hb.lu H hβ]
    · obtain ⟨q, rfl⟩ := (hY w).1 hw
      rw [QA, H.id]
    · obtain ⟨q, rfl⟩ := (hY w).1 hw
      obtain ⟨v, hv⟩ := hp (e y * a * p) ((Q8.cor H y x).2 a p hp0).1;have hv' : e y * a * p = p * (e x * v * e x) := by
        rw [hv]; conv_lhs => rw [← hpr]
        simp only [QA]
      have hc := TA H x (a := e x * v * e x) (b := e x * u * e x)
        (show e x * (e x * v * e x) * e x = e x * v * e x by simp only [← QA, H.id]; simp only [QA, H.id])
        (show e x * (e x * u * e x) * e x = e x * u * e x by simp only [← QA, H.id]; simp only [QA, H.id])
      refine (hY _).2 ⟨e x * v * e x * q, ?_⟩
      calc e y * a * (β * q * e x) = e y * a * p * (e x * u * e x) * q * e x := by
            conv_lhs => rw [hu']
            simp only [QA]
        _ = p * (e x * v * e x * (e x * u * e x)) * q * e x := by rw [hv']; simp only [QA]
        _ = β * (e x * v * e x * q) * e x := by
            rw [hc]; conv_rhs => rw [hu']
            simp only [QA]
    · obtain ⟨q, rfl⟩ := (hY w).1 hw
      exact (hY _).2 ⟨q * e x * a, by simp only [QA]⟩
  have hβY : β ∈ Y := (hY β).2 ⟨1, by rw [mul_one, hb.ru H hβ]⟩
  have hle : b ≤ Y := by
    by_contra hn;exact hβr (hb.Y7 H hYr hn hβY)
  exact fun w hw => (hY w).1 (hle hw)
theorem N5 [FiniteDimensional K A] (H : RH K e) {y x : Fin n} {p : A}
    (hp0 : p ∈ Cor K e y x) (hp : ∀ w ∈ Cor K e y x, ∃ q, w = e y * q * p) {b : Submodule K A}
    (hb : Q8 e y x b) {β : A} (hβ : β ∈ b) (hβr : β ∉ rd b) : ∀ w ∈ b, ∃ q, w = e y * q * β := by
  have hpl : e y * p = p := (Q8.cor H y x).lu H hp0;let Y : Submodule K A := Q3
    ((Q6 K (e y)).comp (Q7 K β))
  have hY : ∀ w, w ∈ Y ↔ ∃ q, w = e y * q * β := fun w =>
    ⟨fun ⟨q, hq⟩ => ⟨q, by rw [← hq]; simp [QA]⟩,fun ⟨q, hq⟩ => ⟨q, by rw [hq]; simp [QA]⟩⟩
  obtain ⟨u, hu⟩ := hp β (hb.J9 hβ);have hu' : β = (e y * u * e y) * p := by
    rw [hu]; conv_lhs => rw [← hpl]
    simp only [QA]
  have hYr : Q8 e y x Y := by
    refine Q8.mk' (fun w hw => ?_) (fun w hw => ?_) (fun a w hw => ?_) (fun a w hw => ?_)
    · obtain ⟨q, rfl⟩ := (hY w).1 hw
      rw [← QA, ← QA, H.id]
    · obtain ⟨q, rfl⟩ := (hY w).1 hw
      rw [QA, hb.ru H hβ]
    · obtain ⟨q, rfl⟩ := (hY w).1 hw
      exact (hY _).2 ⟨a * e y * q, by simp only [QA]⟩
    · obtain ⟨q, rfl⟩ := (hY w).1 hw
      obtain ⟨v, hv⟩ := hp (p * a * e x) ((Q8.cor H y x).2 a p hp0).2;have hv' : p * a * e x = (e y * v * e y) * p := by
        rw [hv]; conv_lhs => rw [← hpl]
        simp only [QA]
      have hc := TA H y (a := e y * v * e y) (b := e y * u * e y)
        (show e y * (e y * v * e y) * e y = e y * v * e y by simp only [← QA, H.id]; simp only [QA, H.id])
        (show e y * (e y * u * e y) * e y = e y * u * e y by simp only [← QA, H.id]; simp only [QA, H.id])
      refine (hY _).2 ⟨q * (e y * v * e y), ?_⟩
      calc e y * q * β * a * e x = e y * q * (e y * u * e y) * (p * a * e x) := by
            conv_lhs => rw [hu']
            simp only [QA]
        _ = e y * q * (e y * v * e y * (e y * u * e y)) * p := by rw [hv', hc]; simp only [QA]
        _ = e y * (q * (e y * v * e y)) * β := by
            conv_rhs => rw [hu']
            simp only [QA]
  have hβY : β ∈ Y := (hY β).2 ⟨1, by rw [mul_one, hb.lu H hβ]⟩
  have hle : b ≤ Y := by
    by_contra hn;exact hβr (hb.Y7 H hYr hn hβY)
  exact fun w hw => (hY w).1 (hle hw)
theorem NV [FiniteDimensional K A](H:RH K e)(y x:Fin n)(h0:Cor K e y x≠⊥) :
  ∃p∈Cor K e y x,(∀w∈Cor K e y x,∃q,w=p*q*e x) ∨
   ∀w∈Cor K e y x,∃q,w=e y*q*p:=by
 obtain⟨p,hp,hpr⟩:=JU h0;refine⟨p,hp,?_⟩;obtain⟨m,hm⟩:=KJ K (A:=A);let I:ℕ→ Submodule K A:=fun k=>(QZ A ^ k).restrictScalars K;have hV:=Q8.cor (K:=K) H y x;let X1:=(Cor K e y y⊓radK K A)*Cor K e y x;let X2:=Cor K e y x*(Cor K e x x⊓radK K A);have hr1:Q8 e y x X1:=(KA H y y).mul H hV;have hr2:Q8 e y x X2:=hV.mul H (KA H x x);have hsum:∀w∈Cor K e y x,w∈rd (Cor K e y x)→ w∈X1⊔X2:=by
  intro w hw hwr;have hw':e y*w*e x=w:=hw;have h1:∀v∈rd (Cor K e y x),e y*v*e x∈X1⊔X2:=by
   intro v hv;obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.1 hv;rw[mul_add,add_mul];refine add_mem (QH ?_) (QK ?_)
   ·refine Submodule.mul_induction_on ha (fun j hj u hu=>?_) fun u v hu hv=>?_
    ·have:e y*(j*u)*e x=(e y*j*e y)*u:=by
      have h2:e y*u=u:=hV.lu H hu;have h3:u*e x=u:=hV.ru H hu
      calc e y*(j*u)*e x=e y*j*(u*e x):=by simp only[QA]
       _=e y*j*(e y*u):=by rw[h3,h2]
       _=_:=by simp only[QA]
     rw[this];exact QD ⟨show e y*(e y*j*e y)*e y=e y*j*e y by simp only[←QA,H.id];simp only[QA,H.id],JA (JJ hj)⟩ hu
    ·rw[mul_add,add_mul];exact add_mem hu hv
   ·refine Submodule.mul_induction_on hb (fun u hu j hj=>?_) fun u v hu hv=>?_
    ·have:e y*(u*j)*e x=u*(e x*j*e x):=by
      have h2:e y*u=u:=hV.lu H hu;have h3:u*e x=u:=hV.ru H hu
      calc e y*(u*j)*e x=(e y*u)*j*e x:=by simp only[QA]
       _=(u*e x)*j*e x:=by rw[h3,h2]
       _=_:=by simp only[QA]
     rw[this];exact QD hu ⟨show e x*(e x*j*e x)*e x=e x*j*e x by simp only[←QA,H.id];simp only[QA,H.id],JA (JJ hj)⟩
    ·rw[mul_add,add_mul];exact add_mem hu hv
  have:=h1 w hwr
  rwa [hw']at this
 have hI:∀k (U:Submodule K A),U≤ radK K A→ I k*U≤ I (k+1):=fun k U hU =>
  Submodule.mul_le.2 fun a ha b hb=>by
   change a*b∈QZ A ^ (k+1);rw[Submodule.pow_succ];exact QS ha (hU hb)
 have hI':∀k (U:Submodule K A),U≤ radK K A→ U*I k≤ I (k+1):=fun k U hU =>
  Submodule.mul_le.2 fun a ha b hb=>by
   change a*b∈QZ A ^ (k+1);rw[Ideal.IsTwoSided.pow_succ];exact QS (hU ha) hb
 have hI0:∀U:Submodule K A,U≤ I 0:=fun U u _=>by
  change u∈QZ A ^ 0;rw[Submodule.pow_zero,Ideal.one_eq_top];exact QR
 have hIm:I m=⊥:=(Submodule.eq_bot_iff _).2 fun w hw=>hm w hw;rcases hr1.chain H hr2 with h|h
 ·left;let Y:Submodule K A:=Q3
   ((Q6 K p).comp (Q7 K (e x)))
  have hY:∀w,w∈Y↔∃q,w=p*q*e x:=fun w =>
   ⟨fun⟨q,hq⟩=>⟨q,by rw[←hq];simp[QA]⟩,fun⟨q,hq⟩=>⟨q,by rw[hq];simp[QA]⟩⟩
  have key:∀k,Cor K e y x≤ Y⊔I k:=by
   intro k
   induction k with
   | zero=>exact(hI0 _).trans le_sup_right
   | succ k ih =>
    have h1:X2≤ Y⊔I (k+1):=by
     refine(mul_le_mul' ih le_rfl).trans ?_;rw[Submodule.sup_mul];refine sup_le_sup (Submodule.mul_le.2 fun w hw s hs=>?_) (hI k _ inf_le_right);obtain⟨q,rfl⟩:=(hY w).1 hw;have hs':e x*s*e x=s:=hs.1;exact(hY _).2 ⟨q*e x*s,by
      conv_lhs=>rw[←hs']
      simp only[←QA];simp only[QA,H.id]⟩
    intro w hw;obtain⟨c,hc⟩:=hV.J1 H hp hpr hw;have h2:=hsum _ (sub_mem hw (QJ _ c hp)) hc;rw[sup_eq_right.2 h]at h2;have h3:p∈Y:=(hY p).2 ⟨1,by rw[mul_one,hV.ru H hp]⟩
    have:=add_mem (h1 h2) (QH (Y.smul_mem c h3))
    rwa [sub_add_cancel]at this
  have:=key m
  rw[hIm,sup_bot_eq]at this;exact fun w hw=>(hY w).1 (this hw)
 ·right;let Y:Submodule K A:=Q3
   ((Q6 K (e y)).comp (Q7 K p))
  have hY:∀w,w∈Y↔∃q,w=e y*q*p:=fun w =>
   ⟨fun⟨q,hq⟩=>⟨q,by rw[←hq];simp[QA]⟩,fun⟨q,hq⟩=>⟨q,by rw[hq];simp[QA]⟩⟩
  have key:∀k,Cor K e y x≤ Y⊔I k:=by
   intro k
   induction k with
   | zero=>exact(hI0 _).trans le_sup_right
   | succ k ih =>
    have h1:X1≤ Y⊔I (k+1):=by
     refine(mul_le_mul' le_rfl ih).trans ?_;rw[Submodule.mul_sup];refine sup_le_sup (Submodule.mul_le.2 fun s hs w hw=>?_) (hI' k _ inf_le_right);obtain⟨q,rfl⟩:=(hY w).1 hw;have hs':e y*s*e y=s:=hs.1;exact(hY _).2 ⟨s*e y*q,by
      conv_lhs=>rw[←hs']
      simp only[←QA];simp only[QA,H.id]⟩
    intro w hw;obtain⟨c,hc⟩:=hV.J1 H hp hpr hw;have h2:=hsum _ (sub_mem hw (QJ _ c hp)) hc;rw[sup_eq_left.2 h]at h2;have h3:p∈Y:=(hY p).2 ⟨1,by rw[mul_one,hV.lu H hp]⟩
    have:=add_mem (h1 h2) (QH (Y.smul_mem c h3))
    rwa [sub_add_cancel]at this
  have:=key m
  rw[hIm,sup_bot_eq]at this;exact fun w hw=>(hY w).1 (this hw)
theorem fac [FiniteDimensional K A](H:RH K e){y l x:Fin n}{U V a:Submodule K A}
  (hU:Q8 e y l U)(hV:Q8 e l x V)(ha:Q8 e y x a)(h:a≤ U*V)(h0:a≠⊥) :
  ∃G F,Q8 e y l G∧Q8 e l x F∧G≤ U∧F≤ V∧star G F=a:=by
 classical
 let P:ℕ→ Prop:=fun m=>∃G F,Q8 e y l G∧Q8 e l x F∧G≤ U∧F≤ V∧a≤ G*F ∧Q0 K G+Q0 K F=m;have hex:∃m,P m:=⟨_,U,V,hU,hV,le_rfl,le_rfl,h,rfl⟩;obtain⟨G,F,hG,hF,hGU,hFV,hle,hm⟩:=Nat.find_spec hex;have hG0:G≠⊥:=by rintro rfl;rw[Submodule.bot_mul]at hle;exact h0 (le_bot_iff.1 hle)
 have hF0:F≠⊥:=by rintro rfl;rw[Submodule.mul_bot]at hle;exact h0 (le_bot_iff.1 hle)
 obtain⟨γ,hγ,hγr⟩:=JU hG0;obtain⟨η,hη,hηr⟩:=JU hF0;have hltG:G⊓rd G < G:=lt_of_le_not_ge inf_le_left fun h=>hG0 (nak (h.trans inf_le_right));have hltF:F⊓rd F < F:=lt_of_le_not_ge inf_le_left fun h=>hF0 (nak (h.trans inf_le_right));have hn1:¬a≤ (G⊓rd G)*F:=fun h =>
  Nat.find_min hex (hm▸Nat.add_lt_add_right (QU hltG) _)
   ⟨_,_,hG.JV,hF,inf_le_left.trans hGU,hFV,h,rfl⟩
 have hn2:¬a≤ G*(F⊓rd F):=fun h =>
  Nat.find_min hex (hm▸Nat.add_lt_add_left (QU hltF) _)
   ⟨_,_,hG,hF.JV,hGU,inf_le_left.trans hFV,h,rfl⟩
 let R:=(G⊓rd G)*F⊔G*(F⊓rd F);have hRr:R≤ rd a:=sup_le (ha.Y7 H (hG.JV.mul H hF) hn1)
  (ha.Y7 H (hG.mul H hF.JV) hn2)
 have hRa:R≤ a:=sup_le ((ha.chain H (hG.JV.mul H hF)).resolve_left hn1)
  ((ha.chain H (hG.mul H hF.JV)).resolve_left hn2)
 have hsub:∀w∈G*F,∃c:K,w - c•(γ*η)∈R:=by
  intro w hw;refine Submodule.mul_induction_on hw (fun u hu v hv=>?_) ?_
  ·obtain⟨c,hc⟩:=hG.J1 H hγ hγr hu;obtain⟨d,hd⟩:=hF.J1 H hη hηr hv;refine⟨c*d,?_⟩
   have:u*v - (c*d)•(γ*η)=(u - c•γ)*v+(c•γ)*(v - d•η):=by rw[sub_mul,mul_sub,QF,QF,QG,smul_smul];abel
   rw[this];exact add_mem (QH (QD
     ⟨sub_mem hu (G.smul_mem c hγ),hc⟩ hv))
    (QK (QD (G.smul_mem c hγ)
     ⟨sub_mem hv (F.smul_mem d hη),hd⟩))
  ·rintro u v ⟨c,hc⟩ ⟨c',hc'⟩;refine⟨c+c',?_⟩;rw[add_smul,add_sub_add_comm];exact add_mem hc hc'
 obtain⟨w,hw,hwr⟩:=JU h0;obtain⟨c,hc⟩:=hsub w (hle hw);have hc0:c≠0:=by
  rintro rfl;rw[zero_smul,sub_zero]at hc;exact hwr (hRr hc)
 have hαη:γ*η∈a:=by
  have:c•(γ*η)∈a:=by
   have:=sub_mem hw (hRa hc)
   rwa [sub_sub_cancel]at this
  exact(Submodule.smul_mem_iff a hc0).1 this
 have hle':G*F≤ a:=by
  intro w hw;obtain⟨c,hc⟩:=hsub w hw
  have:=add_mem (hRa hc) (a.smul_mem c hαη)
  rwa [sub_add_cancel]at this
 have heq:G*F=a:=le_antisymm hle' hle;refine⟨G,F,hG,hF,hGU,hFV,?_⟩;rw[JM,heq];rw[heq];have h1:G*radK K A*F≤ (G⊓rd G)*F:=by
  rw[Submodule.mul_le];intro m hm w hw;refine Submodule.mul_induction_on hm (fun h hh j hj=>?_) fun u v hu hv=>?_
  ·have:h*j*w=h*j*e l*w:=by rw[QA _ (e l),hF.lu H hw]
   rw[this];exact QD ⟨(hG.2 j h hh).2,by rw[QA];exact QK (QD hh (JA hj))⟩ hw
  ·rw[add_mul];exact add_mem hu hv
 exact lt_of_le_not_ge (h1.trans (le_sup_left.trans hRa)) fun h=>hn1 (h.trans h1)
theorem LU [FiniteDimensional K A](H:RH K e){E:Q_S H}(hE:¬(YA H).N E) :
  ∃i,E.1=Cor K e i i:=by
 have hE':¬∀i,E.1≠Cor K e i i:=hE;push Not at hE';exact hE'
theorem KQ [FiniteDimensional K A](H:RH K e){E F u:Q_S H}{i j:Fin n}
  (hE:E.1=Cor K e i i)(hF:F.1=Cor K e j j)(h1:F*u=u)(h2:u*E=u)
  (hu:u≠0):Q8 e j i u.1:=by
 obtain⟨j',i',hR⟩:=u.2;have h3:=Y4 H (h1.symm▸hu:F*u≠0);have h4:=Y4 H (h2.symm▸hu:u*E≠0);obtain rfl:=JI H (hF▸Q8.cor H j j:Q8 e j j F.1) hR
  (h3.2▸(YF H).1 (h1.symm▸hu))
 obtain rfl:=JI H hR (hE▸Q8.cor H i i:Q8 e i i E.1)
  (h4.2▸(YF H).1 (h2.symm▸hu))
 exact hR
theorem Q_J [FiniteDimensional K A](H:RH K e){u:Q_S H}(hu:(YA H).N u) :
  u.1≤ radK K A:=by
 obtain⟨j,i,hR⟩:=u.2;exact(hR.cases H).resolve_right fun h=>hu _ h.2
theorem NL [FiniteDimensional K A](H:RH K e){u:Q_S H}(hu:u.1≤ radK K A) :
  (YA H).N u:=fun i hi =>
 H.ne i (J7 (H.id i) (hu (hi▸(show e i*e i*e i=e i by rw[H.id,H.id]))))
theorem PF [FiniteDimensional K A](H:RH K e){y x:Fin n}{a b:Q_S H}
  (hc:∃p∈Cor K e y x,∀w∈Cor K e y x,∃q,w=p*q*e x)
  (ha:Q8 e y x a.1)(hb:Q8 e y x b.1)(hb0:b≠0)(h:b.1≤ a.1) :
  Ray.LD a b:=by
 obtain⟨p,hp0,hp⟩:=hc;have ha0:a.1≠⊥:=fun h1=>(YF H).1 hb0 (le_bot_iff.1 (h1▸h));obtain⟨α,hα,hαr⟩:=JU ha0;obtain⟨G,hG,h1⟩:=ldp H ha hb hα (N4 H hp0 hp ha hα hαr) h ((YF H).1 hb0);exact⟨⟨G,_,_,hG⟩,Subtype.ext h1.symm⟩
theorem PG [FiniteDimensional K A](H:RH K e){y x:Fin n}{a b:Q_S H}
  (hc:∃p∈Cor K e y x,∀w∈Cor K e y x,∃q,w=e y*q*p)
  (ha:Q8 e y x a.1)(hb:Q8 e y x b.1)(hb0:b≠0)(h:b.1≤ a.1) :
  Ray.RD a b:=by
 obtain⟨p,hp0,hp⟩:=hc;have ha0:a.1≠⊥:=fun h1=>(YF H).1 hb0 (le_bot_iff.1 (h1▸h));obtain⟨α,hα,hαr⟩:=JU ha0;obtain⟨G,hG,h1⟩:=rdp H ha hb hα (N5 H hp0 hp ha hα hαr) h ((YF H).1 hb0);exact⟨⟨G,_,_,hG⟩,Subtype.ext h1.symm⟩
theorem XJ [FiniteDimensional K A](H:RH K e){ζ:Q_S H}
  (hz1:radK K A*ζ.1=⊥)(hz2:ζ.1*radK K A=⊥)
  (hnl:∀i,∀x∈QZ A,e i*x*e i∈radK K A*radK K A) :
  Ray.YI (YA H) (fun a=>a≠0∧a≠ζ):=by
 have hz:∀b,(YA H).N b→ ζ*b=0∧b*ζ=0:=by
  intro b hb;constructor
  ·by_contra h;have h1:=Y4 H h;refine(YF H).1 h ?_;rw[h1.2,eq_bot_iff,←hz2];exact mul_le_mul' le_rfl (Q_J H hb)
  ·by_contra h;have h1:=Y4 H h;refine(YF H).1 h ?_;rw[h1.2,eq_bot_iff,←hz1];exact mul_le_mul' (Q_J H hb) le_rfl
 have hV:∀a:Q_S H,a≠0→ ¬(a≠0∧a≠ζ)→ a=ζ:=fun a h1 h2=>by by_contra h3;exact h2 ⟨h1,h3⟩
 refine⟨fun a h=>h.1,?_,?_,?_,PE H,?_,?_,?_⟩
 ·rintro a b ⟨h1,h2⟩;refine⟨⟨QB h1,?_⟩,⟨QC h1,?_⟩⟩
  ·rintro rfl;by_cases hb:(YA H).N b
   ·exact h1 (hz b hb).1
   ·exact h2 ((YA H).mul_id hb h1)
  ·rintro rfl;by_cases hb:(YA H).N a
   ·exact h1 (hz a hb).2
   ·exact h2 ((YA H).id_mul hb h1)
 ·intro a b h1 h2 h3 h4;rw[hV a h1 h3,hV b h2 h4]
 ·intro a b h1 h2 hb;rw[hV a h1 h2];exact hz b hb
 ·intro E hE;obtain⟨i,hi⟩:=LU H hE;have hS:=KA H i i;have hei:e i∈Cor K e i i:=show e i*e i*e i=e i by rw[H.id,H.id]
  by_cases h0:Cor K e i i⊓radK K A=⊥
  ·right;intro u hu h1 h2;have hR:=KQ H hi hi h1 h2 hu;rcases hR.cases H with h3|h3
   ·exact absurd (le_bot_iff.1 (h0▸le_inf hR.J9 h3)) ((YF H).1 hu)
   ·exact Subtype.ext (h3.2.trans hi.symm)
  ·left;let r:Q_S H:=⟨Cor K e i i⊓radK K A,i,i,hS⟩;have hr0:r≠0:=(YF H).2 h0;refine⟨r,NL H inf_le_right,hr0,?_,?_,?_⟩
   ·refine Subtype.ext ?_;rw[KH,hi];exact KS H hS h0
   ·refine Subtype.ext ?_;rw[KH,hi];exact K6 H hS h0
   ·intro u hu hN h1 h2;have hR:=KQ H hi hi h1 h2 hu;have hle:u.1≤ r.1:=le_inf hR.J9 (Q_J H hN);exact Or.inr ⟨PF H ⟨e i,hei,fun w hw=>⟨w,(show e i*w*e i=w from hw).symm⟩⟩
      hS hR hu hle,PG H ⟨e i,hei,fun w hw=>⟨w,(show e i*w*e i=w from hw).symm⟩⟩
      hS hR hu hle⟩
 ·intro E F hE hF;obtain⟨x,hx⟩:=LU H hE;obtain⟨y,hy⟩:=LU H hF;by_cases h0:Cor K e y x=⊥
  ·left;intro a b ha _ h1 h2 _ _;exact absurd (le_bot_iff.1 (h0▸(KQ H hx hy h1 h2 ha).J9)) ((YF H).1 ha)
  obtain⟨p,hp0,hp|hp⟩:=NV H y x h0
  ·left;intro a b ha hb h1 h2 h3 h4;have hRa:=KQ H hx hy h1 h2 ha;have hRb:=KQ H hx hy h3 h4 hb;rcases hRa.chain H hRb with h|h
   ·exact Or.inr (PF H ⟨p,hp0,hp⟩ hRb hRa ha h)
   ·exact Or.inl (PF H ⟨p,hp0,hp⟩ hRa hRb hb h)
  ·right;intro a b ha hb h1 h2 h3 h4;have hRa:=KQ H hx hy h1 h2 ha;have hRb:=KQ H hx hy h3 h4 hb;rcases hRa.chain H hRb with h|h
   ·exact Or.inr (PG H ⟨p,hp0,hp⟩ hRb hRa ha h)
   ·exact Or.inl (PG H ⟨p,hp0,hp⟩ hRa hRb hb h)
 ·intro a ha E hE h1 h2;obtain⟨i,hi⟩:=LU H hE;have ha0:a≠0:=by
   rintro rfl;have hN:(YA H).N 0:=ha.1;exact ha.2 0 0 hN hN (mul_zero _).symm
  have hR:=KQ H hi hi h1 h2 ha0;have ha0':=(YF H).1 ha0;obtain⟨w,hw,hwr⟩:=JU ha0';obtain⟨l,hl⟩:∃l,a.1≤ (Cor K e i l⊓radK K A)*(Cor K e l i⊓radK K A):=by
   by_contra hcon;push Not at hcon;apply hwr;have h3:∀v∈radK K A*radK K A,e i*v*e i∈rd a.1:=by
    intro v hv;refine Submodule.mul_induction_on hv (fun s hs t ht=>?_) fun u v hu hv=>?_
    ·have h4:e i*(s*t)*e i=∑ l,(e i*s*e l)*(e l*t*e i):=by
      have h5:∀l,(e i*s*e l)*(e l*t*e i)=e i*s*e l*(t*e i):=by
       intro l
       calc _=e i*s*(e l*e l)*(t*e i):=by simp only[QA]
        _=_:=by rw[H.id]
      simp_rw [h5]
      rw[←Finset.sum_mul,←Finset.mul_sum,H.sum,mul_one];simp only[QA]
     rw[h4];refine Submodule.sum_mem _ fun l _=>hR.Y7 H ((KA H i l).mul H (KA H l i))
      (hcon l) (QD ⟨?_,JA (JJ hs)⟩ ⟨?_,JA (JJ ht)⟩)
     ·change e i*(e i*s*e l)*e l=e i*s*e l;simp only[←QA,H.id];simp only[QA,H.id]
     ·change e l*(e l*t*e i)*e i=e l*t*e i;simp only[←QA,H.id];simp only[QA,H.id]
    ·rw[mul_add,add_mul];exact add_mem hu hv
   have h4:=h3 w (by rw[←hR.1 w hw];exact hnl i w (Q_J H ha.1 hw))
   rwa [hR.1 w hw]at h4
  obtain⟨G,F,hG,hF,h3,h4,h5⟩:=fac H (KA H i l) (KA H l i) hR hl ha0';exact ha.2 ⟨G,_,_,hG⟩ ⟨F,_,_,hF⟩ (NL H (h3.trans inf_le_right))
   (NL H (h4.trans inf_le_right)) (Subtype.ext h5.symm)
end RayBase
namespace Ray
structure J2 {S S':Type} [SemigroupWithZero S] [SemigroupWithZero S'](R:Ray S)(R':Ray S')
  (V:S→ Prop)(V':S'→ Prop)(τ:S→ S'):Prop where
 mul:∀a b,τ (a*b)=τ a*τ b
 v:∀{a},V a→ V' (τ a)
 surj:Q5 τ
 inj:∀{b c},V b→ τ c=τ b→ c=b
 hN:∀{a},¬R.N a→ ¬R'.N (τ a)
 n:∀{a},R.N a→ R'.N (τ a)
 Vf:∀a b,V (a*b)→ V a∧V b
namespace J2
variable {S S':Type} [SemigroupWithZero S][SemigroupWithZero S']{R:Ray S}{R':Ray S'}
 {V:S→ Prop}{V':S'→ Prop}{τ:S→ S'}
theorem ld (T:J2 R R' V V' τ){a b:S}(hb:V b)(h:¬LD a b):¬LD (τ a) (τ b):=by
 rintro⟨g,hg⟩;obtain⟨g,rfl⟩:=T.surj g;rw[←T.mul]at hg;exact h ⟨g,(T.inj hb hg.symm).symm⟩
theorem rd (T:J2 R R' V V' τ){a b:S}(hb:V b)(h:¬RD a b):¬RD (τ a) (τ b):=by
 rintro⟨g,hg⟩;obtain⟨g,rfl⟩:=T.surj g;rw[←T.mul]at hg;exact h ⟨g,(T.inj hb hg.symm).symm⟩
theorem cdm (T:J2 R R' V V' τ){a b:S}(h:Cdm R a b):Cdm R' (τ a) (τ b):=by
 obtain⟨e,he,h1,h2⟩:=h;exact⟨τ e,T.hN he,by rw[←T.mul,h1],by rw[←T.mul,h2]⟩
theorem dmn (T:J2 R R' V V' τ){a b:S}(h:Dmn R a b):Dmn R' (τ a) (τ b):=by
 obtain⟨e,he,h1,h2⟩:=h;exact⟨τ e,T.hN he,by rw[←T.mul,h1],by rw[←T.mul,h2]⟩
theorem fr (T:J2 R R' V V' τ){x p q:S}(h:V x)(hx:x=p*q):V q :=(T.Vf p q (hx▸h)).2
theorem fl (T:J2 R R' V V' τ){x p q:S}(h:V x)(hx:x=p*q):V p :=(T.Vf p q (hx▸h)).1
theorem ex (T:J2 R R' V V' τ)(E:Ex R' V'):Ex R V where
 D31:=by
  intro a b c r;intros;have k1:V (b):=T.fr (p:=r) (x:=r*b) (by assumption) (by simp only[QA])
  have k2:V (a):=T.fr (p:=r) (x:=r*a) (by assumption) (by simp only[QA])
  have k3:V (c):=T.fr (p:=r) (x:=r*c) (by assumption) (by simp only[QA])
  apply E.D31 (τ a) (τ b) (τ c) (τ r) <;> (try simp only[←T.mul]) <;>first
   | exact T.v (by assumption)
   | exact T.n (by assumption)
   | exact T.ld (by assumption) (by assumption)
   | exact T.rd (by assumption) (by assumption)
   | exact T.cdm (by assumption)
   | exact T.dmn (by assumption)
   | exact congrArg τ (by assumption)
 D22:=by
  intro a b c d;intros;have k1:V (a):=T.fr (p:=c) (x:=c*a) (by assumption) (by simp only[QA])
  have k2:V (b):=T.fr (p:=c) (x:=c*b) (by assumption) (by simp only[QA])
  have k3:V (c):=T.fl (q:=a) (x:=c*a) (by assumption) (by simp only[QA])
  have k4:V (d):=T.fl (q:=a) (x:=d*a) (by assumption) (by simp only[QA])
  apply E.D22 (τ a) (τ b) (τ c) (τ d) <;> (try simp only[←T.mul]) <;>first
   | exact T.v (by assumption)
   | exact T.n (by assumption)
   | exact T.ld (by assumption) (by assumption)
   | exact T.rd (by assumption) (by assumption)
   | exact T.cdm (by assumption)
   | exact T.dmn (by assumption)
   | exact congrArg τ (by assumption)
 D5i:=by
  intro a b θ c d;intros;have k1:V (a):=T.fr (p:=θ) (x:=θ*a) (by assumption) (by simp only[QA])
  have k2:V (b):=T.fr (p:=θ) (x:=θ*b) (by assumption) (by simp only[QA])
  apply E.D5i (τ a) (τ b) (τ θ) (τ c) (τ d) <;> (try simp only[←T.mul]) <;>first
   | exact T.v (by assumption)
   | exact T.n (by assumption)
   | exact T.ld (by assumption) (by assumption)
   | exact T.rd (by assumption) (by assumption)
   | exact T.cdm (by assumption)
   | exact T.dmn (by assumption)
   | exact congrArg τ (by assumption)
 D5ii:=by
  intro a b θ c d;intros;have k1:V (θ*a):=T.fr (p:=d) (x:=d*θ*a) (by assumption) (by simp only[QA])
  have k2:V (c):=T.fr (p:=d) (x:=d*c) (by assumption) (by simp only[QA])
  have k3:V (d*θ):=T.fl (q:=a) (x:=d*θ*a) (by assumption) (by simp only[QA])
  have k4:V (b):=T.fl (q:=a) (x:=b*a) (by assumption) (by simp only[QA])
  apply E.D5ii (τ a) (τ b) (τ θ) (τ c) (τ d) <;> (try simp only[←T.mul]) <;>first
   | exact T.v (by assumption)
   | exact T.n (by assumption)
   | exact T.ld (by assumption) (by assumption)
   | exact T.rd (by assumption) (by assumption)
   | exact T.cdm (by assumption)
   | exact T.dmn (by assumption)
   | exact congrArg τ (by assumption)
 D5iii:=by
  intro a b θ c d;intros;have k1:V (a):=T.fr (p:=c*θ) (x:=c*θ*a) (by assumption) (by simp only[QA])
  have k2:V (b):=T.fr (p:=c*θ) (x:=c*θ*b) (by assumption) (by simp only[QA])
  have k3:V (c):=T.fl (q:=θ*a) (x:=c*θ*a) (by assumption) (by simp only[QA])
  have k4:V (d):=T.fl (q:=θ*a) (x:=d*θ*a) (by assumption) (by simp only[QA])
  apply E.D5iii (τ a) (τ b) (τ θ) (τ c) (τ d) <;> (try simp only[←T.mul]) <;>first
   | exact T.v (by assumption)
   | exact T.n (by assumption)
   | exact T.ld (by assumption) (by assumption)
   | exact T.rd (by assumption) (by assumption)
   | exact T.cdm (by assumption)
   | exact T.dmn (by assumption)
   | exact congrArg τ (by assumption)
 D5iv:=by
  intro a b θ c d;intros;have k1:V (a):=T.fr (p:=d*θ) (x:=d*θ*a) (by assumption) (by simp only[QA])
  have k2:V (b):=T.fr (p:=d*θ) (x:=d*θ*b) (by assumption) (by simp only[QA])
  have k3:V (θ*a):=T.fr (p:=d) (x:=d*θ*a) (by assumption) (by simp only[QA])
  have k4:V (θ*b):=T.fr (p:=d) (x:=d*θ*b) (by assumption) (by simp only[QA])
  have k5:V (c):=T.fr (p:=d) (x:=d*c) (by assumption) (by simp only[QA])
  apply E.D5iv (τ a) (τ b) (τ θ) (τ c) (τ d) <;> (try simp only[←T.mul]) <;>first
   | exact T.v (by assumption)
   | exact T.n (by assumption)
   | exact T.ld (by assumption) (by assumption)
   | exact T.rd (by assumption) (by assumption)
   | exact T.cdm (by assumption)
   | exact T.dmn (by assumption)
   | exact congrArg τ (by assumption)
 E7a:=by
  intro b₁ p q b₀ a₁ s g;intros;apply E.E7a (τ b₁) (τ p) (τ q) (τ b₀) (τ a₁) (τ s) (τ g) <;> (try simp only[←T.mul]) <;>first
   | exact T.v (by assumption)
   | exact T.n (by assumption)
   | exact T.ld (by assumption) (by assumption)
   | exact T.rd (by assumption) (by assumption)
   | exact T.cdm (by assumption)
   | exact T.dmn (by assumption)
   | exact congrArg τ (by assumption)
 E7b:=by
  intro b a₁ a₂ a₃ c₁ c₂ c₃;intros;have k1:V (b):=T.fr (p:=c₃*c₂*c₁) (x:=c₃*c₂*c₁*b) (by assumption) (by simp only[QA])
  have k2:V (a₁*a₂*a₃):=T.fr (p:=c₃*c₂*c₁) (x:=c₃*c₂*c₁*a₁*a₂*a₃) (by assumption) (by simp only[QA])
  apply E.E7b (τ b) (τ a₁) (τ a₂) (τ a₃) (τ c₁) (τ c₂) (τ c₃) <;> (try simp only[←T.mul]) <;>first
   | exact T.v (by assumption)
   | exact T.n (by assumption)
   | exact T.ld (by assumption) (by assumption)
   | exact T.rd (by assumption) (by assumption)
   | exact T.cdm (by assumption)
   | exact T.dmn (by assumption)
   | exact congrArg τ (by assumption)
 E7c:=by
  intro d p q f m s g;intros;have k1:V (m):=T.fr (p:=d) (x:=d*m) (by assumption) (by simp only[QA])
  have k2:V (p*q):=T.fr (p:=d) (x:=d*p*q) (by assumption) (by simp only[QA])
  apply E.E7c (τ d) (τ p) (τ q) (τ f) (τ m) (τ s) (τ g) <;> (try simp only[←T.mul]) <;>first
   | exact T.v (by assumption)
   | exact T.n (by assumption)
   | exact T.ld (by assumption) (by assumption)
   | exact T.rd (by assumption) (by assumption)
   | exact T.cdm (by assumption)
   | exact T.dmn (by assumption)
   | exact congrArg τ (by assumption)
 E6:=by
  intro b₁ b₂ a₁ a₂ c₁ c₂;intros;have k1:V (b₁*b₂):=T.fr (p:=c₂*c₁) (x:=c₂*c₁*b₁*b₂) (by assumption) (by simp only[QA])
  have k2:V (a₁*a₂):=T.fr (p:=c₂*c₁) (x:=c₂*c₁*a₁*a₂) (by assumption) (by simp only[QA])
  apply E.E6 (τ b₁) (τ b₂) (τ a₁) (τ a₂) (τ c₁) (τ c₂) <;> (try simp only[←T.mul]) <;>first
   | exact T.v (by assumption)
   | exact T.n (by assumption)
   | exact T.ld (by assumption) (by assumption)
   | exact T.rd (by assumption) (by assumption)
   | exact T.cdm (by assumption)
   | exact T.dmn (by assumption)
   | exact congrArg τ (by assumption)
 E7d:=by
  intro b a₁ a₂ a₃ c₁ c₂ g;intros;have k1:V (b):=T.fr (p:=c₂*c₁) (x:=c₂*c₁*b) (by assumption) (by simp only[QA])
  have k2:V (a₁*a₂*a₃):=T.fr (p:=c₂*c₁) (x:=c₂*c₁*a₁*a₂*a₃) (by assumption) (by simp only[QA])
  apply E.E7d (τ b) (τ a₁) (τ a₂) (τ a₃) (τ c₁) (τ c₂) (τ g) <;> (try simp only[←T.mul]) <;>first
   | exact T.v (by assumption)
   | exact T.n (by assumption)
   | exact T.ld (by assumption) (by assumption)
   | exact T.rd (by assumption) (by assumption)
   | exact T.cdm (by assumption)
   | exact T.dmn (by assumption)
   | exact congrArg τ (by assumption)
 E6b:=by
  intro a₁ a₂ c₁ c₂ b s;intros;have k1:V (b):=T.fr (p:=c₂*c₁) (x:=c₂*c₁*b) (by assumption) (by simp only[QA])
  have k2:V (a₁*a₂):=T.fr (p:=c₂*c₁) (x:=c₂*c₁*a₁*a₂) (by assumption) (by simp only[QA])
  apply E.E6b (τ a₁) (τ a₂) (τ c₁) (τ c₂) (τ b) (τ s) <;> (try simp only[←T.mul]) <;>first
   | exact T.v (by assumption)
   | exact T.n (by assumption)
   | exact T.ld (by assumption) (by assumption)
   | exact T.rd (by assumption) (by assumption)
   | exact T.cdm (by assumption)
   | exact T.dmn (by assumption)
   | exact congrArg τ (by assumption)
 Sq:=by
  intro f g h k m₁ m₂ n₁ n₂;intros;have k1:V (n₁*n₂):=T.fr (p:=k) (x:=k*n₁*n₂) (by assumption) (by simp only[QA])
  have k2:V (g):=T.fr (p:=k) (x:=h*f) (by assumption) (by assumption)
  have k3:V (h):=T.fl (q:=f) (x:=h*f) (by assumption) (by simp only[QA])
  have k4:V (m₂*m₁):=T.fl (q:=f) (x:=m₂*m₁*f) (by assumption) (by simp only[QA])
  apply E.Sq (τ f) (τ g) (τ h) (τ k) (τ m₁) (τ m₂) (τ n₁) (τ n₂) <;> (try simp only[←T.mul]) <;>first
   | exact T.v (by assumption)
   | exact T.n (by assumption)
   | exact T.ld (by assumption) (by assumption)
   | exact T.rd (by assumption) (by assumption)
   | exact T.cdm (by assumption)
   | exact T.dmn (by assumption)
   | exact congrArg τ (by assumption)
 C4:=by
  intro a b c d;intros;apply E.C4 (τ a) (τ b) (τ c) (τ d) <;> (try simp only[←T.mul]) <;>first
   | exact T.v (by assumption)
   | exact T.n (by assumption)
   | exact T.ld (by assumption) (by assumption)
   | exact T.rd (by assumption) (by assumption)
   | exact T.cdm (by assumption)
   | exact T.dmn (by assumption)
   | exact congrArg τ (by assumption)
 C6:=by
  intro a b c d e f;intros;apply E.C6 (τ a) (τ b) (τ c) (τ d) (τ e) (τ f) <;> (try simp only[←T.mul]) <;>first
   | exact T.v (by assumption)
   | exact T.n (by assumption)
   | exact T.ld (by assumption) (by assumption)
   | exact T.rd (by assumption) (by assumption)
   | exact T.cdm (by assumption)
   | exact T.dmn (by assumption)
   | exact congrArg τ (by assumption)
theorem op (T:J2 R R' V V' τ):J2 R.op R'.op (fun a=>V a.unop) (fun a=>V' a.unop)
  (fun a=>QX (τ a.unop)) where
 mul a b:=QE (T.mul b.unop a.unop)
 v h:=T.v h
 surj a:=by
  obtain⟨b,hb⟩:=T.surj a.unop;exact⟨QX b,QE hb⟩
 inj hb h:=QE (T.inj hb (congrArg QY h))
 hN h:=T.hN h
 n h:=T.n h
 Vf a b h:=(T.Vf b.unop a.unop h).symm
end J2
end Ray
section Quot
variable {K A B:Type} [Field K][Ring A][Algebra K A][Ring B][Algebra K B]{n:ℕ}
 {e:Fin n→ A}
structure QM [FiniteDimensional K A](H:RH K e)(ζ:Q_S H)(π:A →ₐ[K] B):Prop where
 surj:Q5 π
 ker:∀a,π a=0↔a∈ζ.1
 jac:∀a,π a∈QZ B↔a∈QZ A
 z1:radK K A*ζ.1=⊥
 z2:ζ.1*radK K A=⊥
 z0:ζ≠0
 zJ:ζ.1≤ radK K A
namespace QM
variable [FiniteDimensional K A]{H:RH K e}{ζ:Q_S H}{π:A →ₐ[K] B}
theorem rh (M:QM H ζ π):RH K (fun i=>π (e i)) where
 rep:=U7 (π:A →+* B) M.surj H.rep
 pos:=H.pos
 ne i h:=H.ne i (J7 (H.id i) (M.zJ ((M.ker _).1 h)))
 id i:=by rw[←map_mul,H.id]
 orth i j h:=by rw[←map_mul,H.orth i j h,map_zero]
 sum:=by rw[←map_sum,H.sum,map_one]
 loc i x:=by
  obtain⟨x,rfl⟩:=M.surj x;obtain⟨c,hc⟩:=H.loc i x;refine⟨c,?_⟩;rw[←map_mul,←map_mul,←map_smul,←map_sub];exact(M.jac _).2 hc
 off i j h x:=by
  obtain⟨x,rfl⟩:=M.surj x;rw[←map_mul,←map_mul];exact(M.jac _).2 (H.off i j h x)
theorem fin (M:QM H ζ π):FiniteDimensional K B :=Module.Finite.of_surjective π.toLinearMap M.surj
theorem finrank_lt (M:QM H ζ π):Q0 K B < Q0 K A:=by
 have h1:=LinearMap.finrank_range_add_finrank_ker π.toLinearMap;rw[LinearMap.range_eq_top.2 M.surj,finrank_top]at h1;have h2:0 < Q0 K (Q2 π.toLinearMap):=by
  obtain⟨w,hw,hw0⟩:=(Submodule.ne_bot_iff _).1 ((YF H).1 M.z0);refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨w,(M.ker w).2 hw⟩,fun h=>hw0 ?_⟩;exact congrArg Subtype.val h
 omega
theorem PO (M:QM H ζ π):(radK K A).map π.toLinearMap=radK K B:=by
 ext b;constructor
 ·rintro⟨a,ha,rfl⟩;exact(M.jac a).2 ha
 ·intro hb;obtain⟨a,rfl⟩:=M.surj b;exact⟨a,(M.jac a).1 hb,rfl⟩
theorem hnl (M:QM H ζ π)
  (h:∀i,∀x∈QZ A,e i*x*e i∈radK K A*radK K A) :
  ∀i,∀x∈QZ B,π (e i)*x*π (e i)∈radK K B*radK K B:=by
 intro i x hx;obtain⟨x,rfl⟩:=M.surj x;rw[←map_mul,←map_mul,←M.PO,←Submodule.map_mul];exact⟨_,h i x ((M.jac x).1 hx),rfl⟩
theorem ray {j i:Fin n}{W:Submodule K A}(M:QM H ζ π)(h:Q8 e j i W) :
  Q8 (fun i=>π (e i)) j i (W.map π.toLinearMap):=by
 refine⟨?_,?_⟩
 ·rintro _ ⟨w,hw,rfl⟩;change π (e j)*π w*π (e i)=π w;rw[←map_mul,←map_mul,h.1 w hw]
 ·rintro x _ ⟨w,hw,rfl⟩;obtain⟨x,rfl⟩:=M.surj x;refine⟨⟨e j*x*w,(h.2 x w hw).1,?_⟩,⟨w*x*e i,(h.2 x w hw).2,?_⟩⟩
  ·change π _=π _*π _*π _;rw[map_mul,map_mul]
  ·change π _=π _*π _*π _;rw[map_mul,map_mul]
theorem strict (M:QM H ζ π){j i:Fin n}{X Y:Submodule K A}(hX:Q8 e j i X)
  (hY:Q8 e j i Y)(hn:¬X≤ Y)(hz:X≠ζ.1)
  (h:X.map π.toLinearMap≤ Y.map π.toLinearMap):False:=by
 have hX0:X≠⊥:=fun h=>hn (h▸bot_le);obtain⟨w,hw,hwr⟩:=JU hX0;obtain⟨y,hy,hyw⟩:=h ⟨w,hw,rfl⟩;have hyX:y∈X:=(hX.chain H hY).resolve_left hn hy;have hyr:y∈rd X:=hX.Y7 H hY hn hy;have hk:w - y∈ζ.1:=(M.ker _).1 (by rw[map_sub];exact sub_eq_zero.2 hyw.symm)
 have hkr:w - y∉rd X:=fun h=>hwr (by
  have:=add_mem h hyr;rwa [sub_add_cancel]at this)
 have hkX:w - y∈X:=sub_mem hw hyX;have hk0:w - y≠0:=fun h=>hkr (h▸zero_mem _);obtain⟨j',i',hζ⟩:=ζ.2;have hj:j=j':=by
  by_contra hne;apply hk0;rw[←hX.lu H hkX,←hζ.lu H hk,←QA,H.orth _ _ hne,zero_mul]
 have hi:i=i':=by
  by_contra hne;apply hk0;rw[←hζ.ru H hk,←hX.ru H hkX,QA,H.orth _ _ hne,mul_zero]
 subst hj;subst hi;have h1:X≤ ζ.1:=by by_contra h1;exact hkr (hX.Y7 H hζ h1 hk)
 have h2:ζ.1≤ X:=by
  by_contra h2
  have:=hζ.Y7 H hX h2 hkX
  rw[rd,M.z1,M.z2,sup_bot_eq]at this;exact hk0 ((QI K).1 this)
 exact hz (le_antisymm h1 h2)
theorem TH (M:QM H ζ π)(j i:Fin n) :
  (Cor K e j i).map π.toLinearMap=Cor K (fun i=>π (e i)) j i:=by
 ext b;constructor
 ·rintro⟨a,ha,rfl⟩;have ha':e j*a*e i=a:=ha;change π (e j)*π a*π (e i)=π a;rw[←map_mul,←map_mul,ha']
 ·intro hb;have hb':π (e j)*b*π (e i)=b:=hb;obtain⟨a,rfl⟩:=M.surj b;refine⟨e j*a*e i,?_,?_⟩
  ·change e j*(e j*a*e i)*e i=e j*a*e i;simp only[←QA,H.id];simp only[QA,H.id]
  ·change π _=_;rw[map_mul,map_mul,hb']
noncomputable def τ (M:QM H ζ π)(H':RH K (fun i=>π (e i)))(W:Q_S H):Q_S H' :=⟨W.1.map π.toLinearMap,by
  obtain⟨j,i,h⟩:=W.2;exact⟨j,i,M.ray h⟩⟩
theorem N6 (M:QM H ζ π){W:Q_S H}(h0:W≠0)(hz:W≠ζ) :
  W.1.map π.toLinearMap≠⊥:=by
 intro h;obtain⟨j,i,hW⟩:=W.2;refine M.strict hW (Y:=⊥) ⟨fun w hw=>?_,fun x w hw=>?_⟩
  (fun h1=>(YF H).1 h0 (le_bot_iff.1 h1)) (fun h1=>hz (Subtype.ext h1)) (h▸bot_le)
 ·rw[(QI K).1 hw];simp
 ·rw[(QI K).1 hw];simp
theorem PH (M:QM H ζ π):ζ.1.map π.toLinearMap=⊥:=by
 rw[eq_bot_iff];rintro _ ⟨w,hw,rfl⟩;exact(QI K).2 ((M.ker w).2 hw)
theorem thom [FiniteDimensional K B](M:QM H ζ π)(H':RH K (fun i=>π (e i))) :
  Ray.J2 (YA H) (YA H') (fun a=>a≠0∧a≠ζ) (fun a=>a≠0) (M.τ H') where
 mul U V:=by
  apply Subtype.ext;rw[KH];change (star U.1 V.1).map π.toLinearMap =
   star (U.1.map π.toLinearMap) (V.1.map π.toLinearMap)
  have h1:U.1.map π.toLinearMap*V.1.map π.toLinearMap=(U.1*V.1).map π.toLinearMap :=(Submodule.map_mul _ _ π).symm;have h2:U.1.map π.toLinearMap*radK K B*V.1.map π.toLinearMap =
    (U.1*radK K A*V.1).map π.toLinearMap:=by
   rw[←M.PO];exact((Submodule.map_mul _ _ π).trans
    (congrArg (·*V.1.map π.toLinearMap) (Submodule.map_mul _ _ π))).symm
  by_cases h:U.1*radK K A*V.1 < U.1*V.1
  ·rw[JM h];by_cases hz:U.1*V.1=ζ.1
   ·rw[hz,M.PH,J4];rw[h1,hz,M.PH];exact not_lt_bot
   ·rw[JM,h1];rw[h1,h2];refine lt_of_le_not_ge (Submodule.map_mono h.le) fun h3=>?_;obtain⟨j,l,hU⟩:=U.2;obtain⟨l',i,hV⟩:=V.2;exact M.strict (hU.mul H hV) (hU.J0 H hV _) h.not_ge hz h3
  ·rw[J4 h,Submodule.map_bot,J4];rw[h1,h2];exact fun h3=>h3.not_ge (Submodule.map_mono (K5 H U.2 V.2 h))
 v {a} h:=(YF H').2 (M.N6 h.1 h.2)
 surj W:=by
  obtain⟨j,i,hW⟩:=W.2;refine⟨⟨W.1.comap π.toLinearMap⊓Cor K e j i,j,i,fun w hw=>hw.2,fun x w hw=>?_⟩,?_⟩
  ·refine⟨⟨?_,((Q8.cor H j i).2 x w hw.2).1⟩,⟨?_,((Q8.cor H j i).2 x w hw.2).2⟩⟩
   ·change π _∈W.1;rw[map_mul,map_mul];exact(hW.2 (π x) (π w) hw.1).1
   ·change π _∈W.1;rw[map_mul,map_mul];exact(hW.2 (π x) (π w) hw.1).2
  ·apply Subtype.ext;refine le_antisymm ?_ fun b hb=>?_
   ·rintro _ ⟨w,hw,rfl⟩;exact hw.1
   ·have hb':π (e j)*b*π (e i)=b:=hW.1 b hb;obtain⟨a,rfl⟩:=M.surj b;have h1:π (e j*a*e i)=π a:=by rw[map_mul,map_mul,hb']
    refine⟨e j*a*e i,⟨?_,?_⟩,h1⟩
    ·change π _∈W.1;rw[h1];exact hb
    ·change e j*(e j*a*e i)*e i=e j*a*e i;simp only[←QA,H.id];simp only[QA,H.id]
 inj {b c} hb h:=by
  have h1:c.1.map π.toLinearMap=b.1.map π.toLinearMap:=congrArg Subtype.val h;have hb1:=M.N6 hb.1 hb.2;have hcz:c≠ζ:=by rintro rfl;exact hb1 (h1▸M.PH)
  obtain⟨j,i,hR⟩:=b.2;obtain⟨j',i',hR'⟩:=c.2;obtain⟨hj,hi⟩:=(M.ray hR).uniq H' (h1▸M.ray hR') hb1;subst hj;subst hi;apply Subtype.ext;refine le_antisymm ?_ ?_
  ·by_contra hn;exact M.strict hR' hR hn (fun h=>hcz (Subtype.ext h)) h1.le
  ·by_contra hn;exact M.strict hR hR' hn (fun h=>hb.2 (Subtype.ext h)) h1.ge
 hN {a} ha:=by
  obtain⟨i,hi⟩:=LU H ha;intro h;apply h i;change a.1.map π.toLinearMap=_;rw[hi,M.TH]
 n {a} ha:=by
  intro i hi;refine H.ne i (J7 (H.id i) ((M.jac _).1 ?_));have h1:π (e i)∈Cor K (fun i=>π (e i)) i i:=by rw[←M.TH];exact⟨e i,show e i*e i*e i=e i by rw[H.id,H.id],rfl⟩
  have h2:a.1.map π.toLinearMap=Cor K (fun i=>π (e i)) i i:=hi;rw[←h2]at h1;obtain⟨w,hw,hwe⟩:=h1;have h3:π w=π (e i):=hwe;rw[←h3];exact(M.jac w).2 (Q_J H ha hw)
 Vf:=by
  have hz:∀b,(YA H).N b→ ζ*b=0∧b*ζ=0:=by
   intro b hb;constructor
   ·by_contra h;have h1:=Y4 H h;refine(YF H).1 h ?_;rw[h1.2,eq_bot_iff,←M.z2];exact mul_le_mul' le_rfl (Q_J H hb)
   ·by_contra h;have h1:=Y4 H h;refine(YF H).1 h ?_;rw[h1.2,eq_bot_iff,←M.z1];exact mul_le_mul' (Q_J H hb) le_rfl
  rintro a b ⟨h1,h2⟩;refine⟨⟨QB h1,?_⟩,⟨QC h1,?_⟩⟩
  ·rintro rfl;by_cases hb:(YA H).N b
   ·exact h1 (hz b hb).1
   ·exact h2 ((YA H).mul_id hb h1)
  ·rintro rfl;by_cases hb:(YA H).N a
   ·exact h1 (hz a hb).2
   ·exact h2 ((YA H).id_mul hb h1)
theorem VF [FiniteDimensional K B](M:QM H ζ π)(H':RH K (fun i=>π (e i)))
  (hnl:∀i,∀x∈QZ A,e i*x*e i∈radK K A*radK K A)
  (E:Ray.Ex (YA H') (fun a=>a≠0))
  (E':Ray.Ex (YA H').op (fun a=>a.unop≠0)) :
  Ray.Good (YA H) (fun a=>a≠0∧a≠ζ) :=⟨XJ H M.z1 M.z2 hnl,(M.thom H').ex E,(M.thom H').op.ex E'⟩
end QM
theorem VM [FiniteDimensional K A](H:RH K e)(hJ:∃x∈QZ A,x≠0) :
  ∃(ζ:Q_S H) (B:Type) (_:Ring B) (_:Algebra K B) (π:A →ₐ[K] B),QM H ζ π:=by
 classical
 have hex:∃m,∀x∈QZ A ^ m,x=0:=KJ K;obtain⟨k,hk1,hk2⟩:∃k,(∀x∈QZ A ^ (k+1),x=0) ∧∃x∈QZ A ^ k,x≠0:=by
  have h1:=Nat.find_spec hex;have h2:Nat.find hex≠0:=by
   intro h;rw[h]at h1;obtain⟨x,_,hx0⟩:=hJ;exact hx0 (h1 x (by rw[Submodule.pow_zero,Ideal.one_eq_top];exact QR))
  obtain⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero h2;have h3:=@Nat.find_min _ _ hex k (by omega)
  rw[hk]at h1;refine⟨k,h1,?_⟩
  have:=h3
  push Not at this;exact this
 have hk0:k≠0:=by
  rintro rfl;obtain⟨x,hx,hx0⟩:=hJ;exact hx0 (hk1 x (by rwa [zero_add,Submodule.pow_one]))
 obtain⟨x,hx,hx0⟩:=hk2;obtain⟨j,i,hz0⟩:∃j i,e j*x*e i≠0:=by
  by_contra hcon;push Not at hcon;apply hx0
  have:x=∑ j,∑ i,e j*x*e i:=by
   simp_rw [←Finset.mul_sum,H.sum,mul_one,←Finset.sum_mul,H.sum,one_mul]
  rw[this];exact Finset.sum_eq_zero fun j _=>Finset.sum_eq_zero fun i _=>hcon j i
 have hz:e j*x*e i∈QZ A ^ k:=by
  obtain⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk0
  have:x*e i∈QZ A ^ (k+1):=by
   rw[Submodule.pow_succ]at hx ⊢;refine Submodule.mul_induction_on hx (fun a ha b hb=>?_) fun a b ha hb=>?_
   ·rw[QA];exact QS ha (Ideal.mul_mem_right _ _ hb)
   ·rw[add_mul];exact add_mem ha hb
  rw[QA];exact Ideal.mul_mem_left _ _ this
 generalize hzz:e j*x*e i=z at hz hz0
 have hzl:e j*z=z:=by rw[←hzz,←QA,←QA,H.id]
 have hzr:z*e i=z:=by rw[←hzz,QA,H.id]
 have hl:∀a∈QZ A,a*z=0:=fun a ha=>hk1 _ (by rw[Ideal.IsTwoSided.pow_succ];exact QS ha hz)
 have hr:∀a∈QZ A,z*a=0:=fun a ha=>hk1 _ (by rw[Submodule.pow_succ];exact QS hz ha)
 have hzJ:z∈QZ A:=by
  obtain⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk0;rw[Submodule.pow_succ]at hz;exact Submodule.mul_le.2 (fun a _ b hb=>Ideal.mul_mem_left _ _ hb) hz
 have hal:∀a,∃c:K,a*z=c•z:=by
  intro a;obtain⟨c,hc⟩:=H.loc j a;refine⟨c,?_⟩;have h1:a*z=∑ l,e l*a*e j*z:=by
   simp_rw [QA _ (e j) z,hzl]
   rw[←Finset.sum_mul,←Finset.sum_mul,H.sum,one_mul]
  rw[h1,QQ j]
  ·have:=hl _ hc
   rwa [sub_mul,QF,hzl,sub_eq_zero]at this
  ·intro l _ hlj;exact hl _ (H.off j l (Ne.symm hlj) a)
  ·exact fun h=>absurd (QV j) h
 have har:∀a,∃c:K,z*a=c•z:=by
  intro a;obtain⟨c,hc⟩:=H.loc i a;refine⟨c,?_⟩;have h1:z*a=∑ l,z*(e i*a*e l):=by rw[←Finset.mul_sum,←Finset.mul_sum,H.sum,mul_one,←QA,hzr]
  rw[h1,QQ i]
  ·have:=hr _ hc
   rwa [mul_sub,QG,hzr,sub_eq_zero]at this
  ·intro l _ hli;exact hr _ (H.off l i hli a)
  ·exact fun h=>absurd (QV i) h
 have hsp:∀w,w∈Q4 K {z}↔∃c:K,c•z=w:=fun w =>
  Submodule.mem_span_singleton
 have hζ:Q8 e j i (Q4 K {z}):=by
  refine Q8.mk' (fun w hw=>?_) (fun w hw=>?_) (fun a w hw=>?_) (fun a w hw=>?_)
  ·obtain⟨c,rfl⟩:=(hsp w).1 hw;rw[QG,hzl]
  ·obtain⟨c,rfl⟩:=(hsp w).1 hw;rw[QF,hzr]
  ·obtain⟨c,rfl⟩:=(hsp w).1 hw;obtain⟨d,hd⟩:=hal (e j*a);rw[QG,hd];exact QJ _ _ (QJ _ _ (QL z))
  ·obtain⟨c,rfl⟩:=(hsp w).1 hw;obtain⟨d,hd⟩:=har (a*e i);rw[QA,QF,hd];exact QJ _ _ (QJ _ _ (QL z))
 let I:Ideal A :=
  {carrier:=Q4 K {z}
   add_mem':=fun ha hb=>add_mem ha hb
   zero_mem':=zero_mem _
   smul_mem':=fun a w hw=>by
    obtain⟨c,rfl⟩:=(hsp w).1 hw;obtain⟨d,hd⟩:=hal a;change a*(c•z)∈Q4 K {z};rw[QG,hd];exact QJ _ _ (QJ _ _ (QL z)) }
 have hI:∀w,w∈I↔w∈Q4 K {z}:=fun w=>Iff.rfl;have hIt:I.IsTwoSided:=⟨fun {w} a hw=>by
  obtain⟨c,rfl⟩:=(hsp w).1 ((hI w).1 hw);obtain⟨d,hd⟩:=har a;rw[hI,QF,hd];exact QJ _ _ (QJ _ _ (QL z))⟩
 have hIJ:I≤ QZ A:=fun w hw=>by
  obtain⟨c,rfl⟩:=(hsp w).1 ((hI w).1 hw);exact(radK K A).smul_mem c hzJ
 refine⟨⟨Q4 K {z},j,i,hζ⟩,A ⧸ I,inferInstance,inferInstance,Ideal.Quotient.mkₐ K I,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact Ideal.Quotient.mkₐ_surjective K I
 ·intro a;rw[Ideal.Quotient.mkₐ_eq_mk];exact Ideal.Quotient.eq_zero_iff_mem
 ·intro a;rw[Ideal.Quotient.mkₐ_eq_mk,Ring.jacobson_quotient_of_le hIJ];constructor
  ·rintro⟨b,hb,hab⟩;have h1:b - a∈I:=Ideal.Quotient.eq.1 hab
   have:=sub_mem hb (hIJ h1)
   rwa [sub_sub_cancel]at this
  ·exact fun ha=>⟨a,ha,rfl⟩
 ·rw[eq_bot_iff];refine Submodule.mul_le.2 fun a ha w hw=>?_;obtain⟨c,rfl⟩:=(hsp w).1 hw;rw[QG,hl a ha,smul_zero];exact zero_mem _
 ·rw[eq_bot_iff];refine Submodule.mul_le.2 fun w hw a ha=>?_;obtain⟨c,rfl⟩:=(hsp w).1 hw;rw[QF,hr a ha,smul_zero];exact zero_mem _
 ·refine(YF H).2 fun h=>hz0 ?_;have h1:z∈Q4 K {z}:=QL z;have h2:Q4 K {z}=⊥:=h;rw[h2]at h1;exact(QI K).1 h1
 ·exact fun w hw=>hIJ hw
end Quot
namespace Ray
section Targets
variable {S:Type} [SemigroupWithZero S]
structure Dia (R:Ray S)(α γ β δ ω η:S):Prop where
 aα:R.Q9 α
 aβ:R.Q9 β
 aδ:R.Q9 δ
 nγ:R.N γ
 nω:R.N ω
 nη:R.N η
 eq:α*γ=β*δ
 sq:ω*α=γ*η
 ne:α*ω*α*γ≠0
 ηω:η*ω=0
 r1:∀e u,¬R.N e→ e*α=α→ u≠0→ R.N u→ e*u=u→ u*e=u→ u=α*ω
 t1:∀e u,¬R.N e→ γ*e=γ→ u≠0→ R.N u→ e*u=u→ u*e=u→ u=η*γ
 ωγ:¬LD γ ω
 γω:¬LD ω γ
 βr:¬LD β (α*ω)
 δt:¬RD δ (η*γ)
 into:∀c,R.Q9 c→ α*ω*c≠0→ c=α∨c=β
 uniq:∀g d,α*g=β*d→ α*g≠0→ ∃k,g=γ*k∧d=δ*k
def Sh (T:S→ Prop)(θ ρ s:S):Prop:=s≠0∧∃u a v,T a∧ρ=u*a*v∧s=u*θ*a*v
structure YW (R:Ray S)(z:S)(T:S→ Prop)(θ ρ₀ σ₀:S):Prop where
 arr:∀a,T a→ R.Q9 a
 nθ:R.N θ
 uniq:∀ρ s s',ρ≠0→ Sh T θ ρ s→ Sh T θ ρ s'→ s=s'
 zl:∀ρ σ s,R.N ρ→ R.N σ→ ρ*σ=0→ ρ≠0→ σ≠0→ Sh T θ ρ s→ s*σ≠0→ ρ=ρ₀∧σ=σ₀
 zr:∀ρ σ s,R.N ρ→ R.N σ→ ρ*σ=0→ ρ≠0→ σ≠0→ Sh T θ σ s→ ρ*s≠0→ ρ=ρ₀∧σ=σ₀
 leib:∀ρ σ s,R.N ρ→ R.N σ→ ρ*σ≠0→ Sh T θ (ρ*σ) s → (∃t,Sh T θ ρ t∧t*σ=s)∨(∃t,Sh T θ σ t∧ρ*t=s)∨(ρ=ρ₀∧σ=σ₀)
 once:∀ρ σ t t',ρ≠0→ σ≠0→ Sh T θ ρ t→ Sh T θ σ t'→ (t*σ=0∨ρ*t'=0)∧t*t'=0
 main:(ρ₀*σ₀≠0∧Sh T θ (ρ₀*σ₀) z∧(∀t,Sh T θ ρ₀ t→ t*σ₀=0)∧(∀t,Sh T θ σ₀ t→ ρ₀*t=0)) ∨
  (ρ₀*σ₀=0∧(((∃t,Sh T θ σ₀ t∧ρ₀*t=z)∧∀t,Sh T θ ρ₀ t→ t*σ₀=0) ∨
   ((∃t,Sh T θ ρ₀ t∧t*σ₀=z)∧∀t,Sh T θ σ₀ t→ ρ₀*t=0)))
def T2 (R:Ray S)(V:S→ Prop):Prop:=∀z μ a c b d,z≠0→ ¬V z→ V μ→ R.Cdm z μ→ R.Dmn z μ → R.N a→ R.N b→ R.N c→ R.N d→ a*c=μ→ b*d=μ→ ¬R.YD (a,c) (b,d) → ∃α γ β δ T θ,R.N α∧R.N γ∧R.N β∧R.N δ∧α*γ=μ∧β*δ=μ∧YW R z T θ β δ ∧∀p q,R.N p→ R.N q→ p*q=μ→ R.YD (p,q) (α,γ)∨(p=β∧q=δ)
def T0 (R:Ray S)(V:S→ Prop):Prop:=∀(z:S)(E:S→ S→ Prop),z≠0→ ¬V z → (∀ρ σ,E ρ σ→ R.N ρ∧R.N σ∧ρ≠0∧σ≠0∧ρ*σ=0∧∃τ,R.N τ∧ρ*τ*σ=z) → (∀a b σ,R.N a→ R.N b→ a*b≠0→ E (a*b) σ→ b*σ≠0∧E a (b*σ)) → (∀ρ a b,R.N a→ R.N b→ a*b≠0→ E ρ (a*b)→ ρ*a≠0∧E (ρ*a) b) → ∀ρ σ,E ρ σ→ R.Q9 ρ∧R.Q9 σ
end Targets
end Ray
namespace Ray
section D1Base
variable {S:Type} [SemigroupWithZero S]{R:Ray S}{V:S→ Prop}
theorem LD.trans {a b c:S}(h:LD a b)(h':LD b c):LD a c:=by
 obtain⟨g,rfl⟩:=h;obtain⟨g',rfl⟩:=h';exact⟨g*g',QA _ _ _⟩
theorem RD.trans {a b c:S}(h:RD a b)(h':RD b c):RD a c:=by
 obtain⟨g,rfl⟩:=h;obtain⟨g',rfl⟩:=h';exact⟨g'*g,(QA _ _ _).symm⟩
theorem LD.mr {a b:S}(h:LD a b)(c:S):LD a (b*c):=by
 obtain⟨g,rfl⟩:=h;exact⟨g*c,QA _ _ _⟩
theorem RD.ml {a b:S}(h:RD a b)(c:S):RD a (c*b):=by
 obtain⟨g,rfl⟩:=h;exact⟨c*g,(QA _ _ _).symm⟩
theorem LD.ml {a b:S}(h:LD a b)(c:S):LD (c*a) (c*b):=by
 obtain⟨g,rfl⟩:=h;exact⟨g,(QA _ _ _).symm⟩
theorem RD.mr {a b:S}(h:RD a b)(c:S):RD (a*c) (b*c):=by
 obtain⟨g,rfl⟩:=h;exact⟨g,QA _ _ _⟩
theorem LD.N7 {a b c:S}(h:LD (a*b) c):LD a c:=by
 obtain⟨g,rfl⟩:=h;exact⟨b*g,QA _ _ _⟩
theorem RD.N7 {a b c:S}(h:RD (a*b) c):RD b c:=by
 obtain⟨g,rfl⟩:=h;exact⟨g*a,(QA _ _ _).symm⟩
theorem LD.self (a b:S):LD a (a*b):=⟨b,rfl⟩
theorem RD.self (a b:S):RD b (a*b):=⟨a,rfl⟩
theorem LD.rfl' (R:Ray S){a:S}(h:a≠0):LD a a:=by
 obtain⟨e,_,h⟩:=R.Y3 h;exact⟨e,h.symm⟩
theorem RD.rfl' (R:Ray S){a:S}(h:a≠0):RD a a:=by
 obtain⟨e,_,h⟩:=R.Y9 h;exact⟨e,h.symm⟩
theorem JB (R:Ray S){a b:S}(h:R.N a)(h0:a*b≠0):R.N (a*b):=by
 by_cases hb:R.N b
 ·exact R.N_mul h hb h0
 ·rwa [R.mul_id hb h0]
theorem J5 (R:Ray S){a b:S}(h:R.N b)(h0:a*b≠0):R.N (a*b):=by
 by_cases ha:R.N a
 ·exact R.N_mul ha h h0
 ·rwa [R.id_mul ha h0]
theorem YV (R:Ray S){a b e:S}(he:¬R.N e)(h0:a*b≠0)(h:e*b=b):a*e=a:=by
 have h1:a*e*b≠0:=by rwa [QA,h]
 exact R.mul_id he (QB h1)
theorem YR (R:Ray S){a b e:S}(he:¬R.N e)(h0:a*b≠0)(h:a*e=a):e*b=b:=by
 have h1:a*(e*b)≠0:=by rwa [←QA,h]
 exact R.id_mul he (QC h1)
theorem YX (R:Ray S){a b e:S}(he:¬R.N e)(h0:a*b≠0)(h:e*(a*b)=a*b) :
  e*a=a:=by
 rw[←QA]at h;exact R.id_mul he (QB (h▸h0))
theorem Y6 (R:Ray S){a b e:S}(he:¬R.N e)(h0:a*b≠0)(h:a*b*e=a*b) :
  b*e=b:=by
 rw[QA]at h;exact R.mul_id he (QC (h▸h0))
theorem mid (R:Ray S){a b:S}(h0:a*b≠0):∃e,¬R.N e∧a*e=a∧e*b=b:=by
 obtain⟨e,he,h⟩:=R.Y9 (QC h0);exact⟨e,he,YV R he h0 h,h⟩
theorem Q9.ld {a b:S}(h:R.Q9 a)(h0:a≠0)(hb:R.N b)(hd:LD b a):a=b:=by
 obtain⟨g,rfl⟩:=hd;by_cases hg:R.N g
 ·exact absurd rfl (h.2 b g hb hg)
 ·exact R.mul_id hg h0
theorem Q9.rd {a b:S}(h:R.Q9 a)(h0:a≠0)(hb:R.N b)(hd:RD b a):a=b:=by
 obtain⟨g,rfl⟩:=hd;by_cases hg:R.N g
 ·exact absurd rfl (h.2 g b hg hb)
 ·exact R.id_mul hg h0
namespace YI
variable (H:YI R V)
include H
theorem nil {u x v:S}(h:x=u*x*v)(h0:x≠0)(hN:R.N x)(hu:R.N u∨R.N v):False:=by
 obtain⟨d,D,-,hd⟩:=H.len;have h1:u*x*v≠0:=h▸h0;have h2:=QB h1;have a1:d x≤ d (u*x):=by
  by_cases h3:R.N u
  ·exact(hd u x h3 hN h2).2.le
  ·rw[R.id_mul h3 h2]
 have a2:d (u*x)≤ d (u*x*v):=by
  by_cases h3:R.N v
  ·exact(hd _ v (J5 R hN h2) h3 h1).1.le
  ·rw[R.mul_id h3 h1]
 rw[←h]at a2;rcases hu with hu|hv
 ·have:=(hd u x hu hN h2).2
  omega
 ·have:=(hd _ v (J5 R hN h2) hv h1).1
  rw[←h]at this;omega
theorem PI {u x:S}(h:x=u*x)(h0:x≠0)(hN:R.N x)(hu:R.N u):False:=by
 obtain⟨e,he,h1⟩:=R.Y3 h0;exact H.nil (u:=u) (v:=e) (by rw[←h,h1]) h0 hN (Or.inl hu)
theorem PJ {x v:S}(h:x=x*v)(h0:x≠0)(hN:R.N x)(hv:R.N v):False:=by
 obtain⟨e,he,h1⟩:=R.Y9 h0;exact H.nil (u:=e) (v:=v) (by rw[h1,←h]) h0 hN (Or.inr hv)
theorem YU {a:S}(h:V a):a≠0:=H.V0 a h
theorem V_l {a b:S}(h:V (a*b)):V a:=(H.Vf a b h).1
theorem V_r {a b:S}(h:V (a*b)):V b:=(H.Vf a b h).2
theorem YL {a b:S}(hb:R.N b)(h0:a*b≠0):V a:=by
 by_contra h;exact h0 (H.Vs a b (QB h0) h hb).1
theorem YQ {a b:S}(hb:R.N b)(h0:b*a≠0):V a:=by
 by_contra h;exact h0 (H.Vs a b (QC h0) h hb).2
theorem par {a b:S}(ha:a≠0)(hb:b≠0)(h:R.Cdm a b)(h':R.Dmn a b) :
  LD a b∨LD b a∨RD a b∨RD b a:=by
 obtain⟨f,hf,h1,h2⟩:=h;obtain⟨e,he,h3,h4⟩:=h';rcases H.one e f he hf with h|h
 ·rcases h a b ha hb h1 h3 h2 h4 with h|h
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
 ·rcases h a b ha hb h1 h3 h2 h4 with h|h
  ·exact Or.inr (Or.inr (Or.inl h))
  ·exact Or.inr (Or.inr (Or.inr h))
theorem last {a:S}(hN:R.N a)(h0:a≠0) :
  R.Q9 a∨∃s q,R.Q9 s∧R.N q∧a=s*q:=by
 obtain⟨d,D,-,hd⟩:=H.len;by_cases h:R.Q9 a
 ·exact Or.inl h
 simp only[Q9,hN,true_and,not_forall,not_not]at h;obtain⟨x,y,hx,hy,h⟩:=h;obtain⟨s,q,hs,hq,e,-⟩:=LI hd _ x y le_rfl hx hy (h▸h0);exact Or.inr ⟨s,q,hs,hq,h.trans e.symm⟩
theorem first {a:S}(hN:R.N a)(h0:a≠0) :
  R.Q9 a∨∃q s,R.N q∧R.Q9 s∧a=q*s:=by
 obtain⟨d,D,-,hd⟩:=H.len;exact LV hd _ a le_rfl hN h0
theorem last' {a:S}(hN:R.N a)(h0:a≠0):∃s q,R.Q9 s∧a=s*q:=by
 rcases H.last hN h0 with h|⟨s,q,hs,-,h⟩
 ·obtain⟨e,-,h1⟩:=R.Y3 h0;exact⟨a,e,h,h1.symm⟩
 ·exact⟨s,q,hs,h⟩
theorem K7 {a e:S}(h:R.Q9 a)(he:¬R.N e)(h1:e*a=a)(h2:a*e=a):False :=H.noloop a h e he h1 h2
end YI
variable (R) in
def YZ (r:S):Prop:=R.N r∧r≠0∧∃e,¬R.N e∧e*r=r∧r*e=r ∧∀u,u≠0→ R.N u→ e*u=u→ u*e=u→ u=r∨(LD r u∧RD r u)
theorem YI.KR (H:YI R V){u e:S}(h0:u≠0)(hN:R.N u)(he:¬R.N e)(h1:e*u=u)
  (h2:u*e=u):∃r,R.YZ r∧e*r=r∧r*e=r∧(u=r∨(LD r u∧RD r u)):=by
 rcases H.gen e he with⟨r,hr,hr0,h3,h4,h5⟩|h
 ·exact⟨r,⟨hr,hr0,e,he,h3,h4,h5⟩,h3,h4,h5 u h0 hN h1 h2⟩
 ·exact absurd hN (h u h0 h1 h2▸he)
theorem YZ.dvd {r u e:S}(h:R.YZ r)(he:¬R.N e)(hr:e*r=r)(h0:u≠0)(hN:R.N u)
  (h1:e*u=u)(h2:u*e=u):u=r∨(LD r u∧RD r u):=by
 obtain⟨-,hr0,f,hf,h3,h4,h5⟩:=h;have e1:e*f=f:=by
  have:e*f*r≠0:=by rwa [QA,h3,hr]
  exact R.id_mul he (QB this)
 have e2:e*f=e:=by
  have:e*f*r≠0:=by rwa [QA,h3,hr]
  exact R.mul_id hf (QB this)
 have:e=f:=e2.symm.trans e1
 subst this;exact h5 u h0 hN h1 h2
theorem YZ.LZ (H:YI R V){r:S}(h:R.YZ r):¬R.Q9 r:=by
 obtain⟨-,-,e,he,h1,h2,-⟩:=h;exact fun ha=>H.K7 ha he h1 h2
open MulOpposite in
theorem YS {a b:Sᵐᵒᵖ}:LD a b↔RD a.unop b.unop :=⟨fun⟨g,h⟩=>⟨g.unop,congrArg unop h⟩,fun⟨g,h⟩=>⟨QX g,unop_injective h⟩⟩
open MulOpposite in
theorem JC {a b:Sᵐᵒᵖ}:RD a b↔LD a.unop b.unop :=⟨fun⟨g,h⟩=>⟨g.unop,congrArg unop h⟩,fun⟨g,h⟩=>⟨QX g,unop_injective h⟩⟩
open MulOpposite in
theorem Y5 {a b:Sᵐᵒᵖ}:R.op.Cdm a b↔R.Dmn a.unop b.unop :=⟨fun⟨e,h,h1,h2⟩=>⟨e.unop,h,congrArg unop h1,congrArg unop h2⟩,fun⟨e,h,h1,h2⟩=>⟨QX e,h,unop_injective h1,unop_injective h2⟩⟩
open MulOpposite in
theorem JP {a b:Sᵐᵒᵖ}:R.op.Dmn a b↔R.Cdm a.unop b.unop :=⟨fun⟨e,h,h1,h2⟩=>⟨e.unop,h,congrArg unop h1,congrArg unop h2⟩,fun⟨e,h,h1,h2⟩=>⟨QX e,h,unop_injective h1,unop_injective h2⟩⟩
open MulOpposite in
theorem L2 {a:Sᵐᵒᵖ}:R.op.Q9 a↔R.Q9 a.unop :=⟨fun h=>⟨h.1,fun x y hx hy e=>h.2 (QX y) (QX x) hy hx (unop_injective e)⟩,fun h=>⟨h.1,fun x y hx hy e=>h.2 y.unop x.unop hy hx (congrArg unop e)⟩⟩
open MulOpposite in
theorem L5 {r:Sᵐᵒᵖ}:R.op.YZ r↔R.YZ r.unop:=by
 constructor
 ·rintro⟨h,h0,e,he,h1,h2,h3⟩;refine⟨h,Y2 h0,e.unop,he,congrArg unop h2,congrArg unop h1,fun u hu hN h4 h5=>?_⟩;rcases h3 (QX u) (fun h=>hu (congrArg unop h)) hN (unop_injective h5) (unop_injective h4)with h|h
  ·exact Or.inl (congrArg unop h)
  ·exact Or.inr ⟨JC.1 h.2,YS.1 h.1⟩
 ·rintro⟨h,h0,e,he,h1,h2,h3⟩;refine⟨h,fun h=>h0 (congrArg unop h),QX e,he,unop_injective h2,unop_injective h1,fun u hu hN h4 h5=>?_⟩;rcases h3 u.unop (Y2 hu) hN (congrArg unop h5) (congrArg unop h4)with h|h
  ·exact Or.inl (unop_injective h)
  ·exact Or.inr ⟨YS.2 h.2,JC.2 h.1⟩
open MulOpposite in
theorem YI.op (H:YI R V):YI R.op (fun a:Sᵐᵒᵖ=>V a.unop) where
 V0 a h h':=H.V0 _ h (congrArg unop h')
 Vf a b h:=(H.Vf b.unop a.unop h).symm
 Vz a b ha hb h h':=unop_injective (H.Vz _ _ (Y2 ha) (Y2 hb) h h')
 Vs a b ha h hb:=by
  have:=H.Vs a.unop b.unop (Y2 ha) h hb
  exact⟨unop_injective this.2,unop_injective this.1⟩
 len:=by
  obtain⟨d,D,h1,h2⟩:=H.len;exact⟨fun a=>d a.unop,D,fun a=>h1 _,fun a b ha hb h0 =>
   (h2 b.unop a.unop hb ha (Y2 h0)).symm⟩
 gen e he:=by
  rcases H.gen e.unop he with⟨r,hr,hr0,h1,h2,h3⟩|h
  ·refine Or.inl ⟨QX r,hr,fun h=>hr0 (congrArg unop h),unop_injective h2,unop_injective h1,fun u hu hN h4 h5=>?_⟩;rcases h3 u.unop (Y2 hu) hN (congrArg unop h5) (congrArg unop h4)with h|h
   ·exact Or.inl (unop_injective h)
   ·exact Or.inr ⟨YS.2 h.2,JC.2 h.1⟩
  ·exact Or.inr fun u hu h4 h5=>unop_injective
    (h u.unop (Y2 hu) (congrArg unop h5) (congrArg unop h4))
 one e f he hf:=by
  rcases H.one f.unop e.unop hf he with h|h
  ·refine Or.inr fun a b ha hb h1 h2 h3 h4=>?_;rw[JC,JC];exact h _ _ (Y2 ha) (Y2 hb) (congrArg unop h2) (congrArg unop h1) (congrArg unop h4)
    (congrArg unop h3)
  ·refine Or.inl fun a b ha hb h1 h2 h3 h4=>?_;rw[YS,YS];exact h _ _ (Y2 ha) (Y2 hb) (congrArg unop h2) (congrArg unop h1) (congrArg unop h4)
    (congrArg unop h3)
 noloop a ha e he h1 h2:=H.noloop a.unop (L2.1 ha) e.unop he (congrArg unop h2) (congrArg unop h1)
theorem JS {a:Sᵐᵒᵖ}:R.op.N a↔R.N a.unop:=Iff.rfl
theorem Ex.oo (E:Ex R V):Ex R.op.op (fun a:Sᵐᵒᵖᵐᵒᵖ=>V a.unop.unop) where
 D31 a b c r:=by
  simpa only[YS,JC,Y5,JP,JS,QO]using
   E.D31 a.unop.unop b.unop.unop c.unop.unop r.unop.unop
 D22 a b c d:=by
  simpa only[YS,JC,Y5,JP,JS,QO]using
   E.D22 a.unop.unop b.unop.unop c.unop.unop d.unop.unop
 D5i a b t c d:=by
  simpa only[YS,JC,Y5,JP,JS,QO]using
   E.D5i a.unop.unop b.unop.unop t.unop.unop c.unop.unop d.unop.unop
 D5ii a b t c d:=by
  simpa only[YS,JC,Y5,JP,JS,QO]using
   E.D5ii a.unop.unop b.unop.unop t.unop.unop c.unop.unop d.unop.unop
 D5iii a b t c d:=by
  simpa only[YS,JC,Y5,JP,JS,QO]using
   E.D5iii a.unop.unop b.unop.unop t.unop.unop c.unop.unop d.unop.unop
 D5iv a b t c d:=by
  simpa only[YS,JC,Y5,JP,JS,QO]using
   E.D5iv a.unop.unop b.unop.unop t.unop.unop c.unop.unop d.unop.unop
 E7a a b c d e f g:=by
  simpa only[YS,JC,Y5,JP,JS,QO]using
   E.E7a a.unop.unop b.unop.unop c.unop.unop d.unop.unop e.unop.unop f.unop.unop g.unop.unop
 E7b a b c d e f g:=by
  simpa only[YS,JC,Y5,JP,JS,QO]using
   E.E7b a.unop.unop b.unop.unop c.unop.unop d.unop.unop e.unop.unop f.unop.unop g.unop.unop
 E7c a b c d e f g:=by
  simpa only[YS,JC,Y5,JP,JS,QO]using
   E.E7c a.unop.unop b.unop.unop c.unop.unop d.unop.unop e.unop.unop f.unop.unop g.unop.unop
 E6 a b c d e f:=by
  simpa only[YS,JC,Y5,JP,JS,QO]using
   E.E6 a.unop.unop b.unop.unop c.unop.unop d.unop.unop e.unop.unop f.unop.unop
 E7d a b c d e f g:=by
  simpa only[YS,JC,Y5,JP,JS,QO]using
   E.E7d a.unop.unop b.unop.unop c.unop.unop d.unop.unop e.unop.unop f.unop.unop g.unop.unop
 E6b a b c d e f:=by
  simpa only[YS,JC,Y5,JP,JS,QO]using
   E.E6b a.unop.unop b.unop.unop c.unop.unop d.unop.unop e.unop.unop f.unop.unop
 Sq a b c d e f g h n1 n2 h1:=by
  simpa only[YS,JC,Y5,JP,QO]using
   E.Sq a.unop.unop b.unop.unop c.unop.unop d.unop.unop e.unop.unop f.unop.unop g.unop.unop h.unop.unop
    n1 n2 (congrArg (fun x=>QY (QY x)) h1)
 C4 a b c d:=by
  simpa only[YS,JC,Y5,JP,JS,QO]using
   E.C4 a.unop.unop b.unop.unop c.unop.unop d.unop.unop
 C6 a b c d e f:=by
  simpa only[YS,JC,Y5,JP,JS,QO]using
   E.C6 a.unop.unop b.unop.unop c.unop.unop d.unop.unop e.unop.unop f.unop.unop
theorem Good.op (h:Good R V):Good R.op (fun a:Sᵐᵒᵖ=>V a.unop):=⟨h.base.op,h.exop,h.ex.oo⟩
end D1Base
end Ray
namespace Ray
section TZero
variable {S:Type} [SemigroupWithZero S]{R:Ray S}{V:S→ Prop}
theorem NT (hG:Good R V){α q N₀:S}(hα:R.Q9 α)(hq:R.N q)(hN:R.N N₀)
  (h1:N₀*q*α=0)(h2:N₀*q*q*α≠0)(h3:¬LD α (q*α)):False:=by
 have B:=hG.base;have e1:N₀*(q*q*α)=N₀*q*q*α:=by simp only[QA]
 have v1:V (q*q*α):=B.YQ hN (e1▸h2);have v2:V (q*α):=B.V_r (a:=q) (by rwa [←QA])
 have v3:V (q*q):=B.V_l v1;have a0:α≠0:=B.YU (B.V_r v2);have n1:¬LD α q:=fun h=>h3 (h.mr α);have n2:¬LD q α:=fun h=>n1 (by rw[←hα.ld a0 hq h];exact LD.rfl' R a0)
 obtain⟨e,he,qe,eq⟩:=mid R (B.YU v3);have ea:e*α=α:=YR R he (B.YU v2) qe;obtain⟨q₁,q₂,hq₁,hq₂,rfl⟩:∃x y,R.N x∧R.N y∧q=x*y:=by
  rcases B.last hq (B.YU (B.V_l v3))with h|⟨s,q',hs,hq',h⟩
  ·exact(B.K7 h he eq qe).elim
  ·exact⟨s,q',hs.1,hq',h⟩
 have n3:¬LD q₁ α:=fun h=>by
  have:=hα.ld a0 hq₁ h
  subst this;exact n1 (LD.self _ _)
 have eq1:e*q₁=q₁:=YX R he (B.YU (B.V_l v3)) eq;by_cases hA:LD α (q₁*q₂*(q₁*q₂)*α)
 ·obtain⟨ξ,hξ⟩:=hA;have hξ0:α*ξ≠0:=hξ▸B.YU v1;have vξ:V (α*ξ):=hξ▸v1;have hξN:R.N ξ:=by
   by_contra h;rw[R.mul_id h hξ0]at hξ;exact B.PI hξ.symm a0 hα.1 (R.N_mul hq hq (B.YU v3))
  by_cases hB:RD α ξ
  ·obtain⟨ζ,rfl⟩:=hB;have h5:q₁*q₂*(q₁*q₂)=α*ζ:=R.YE (hξ.trans (QA _ _ _).symm) (B.YU v1);have h6:N₀*α*(ζ*α)≠0:=by
    have:N₀*α*(ζ*α)=N₀*(α*ζ)*α:=by simp only[QA]
    rw[this,←h5];simpa only[QA]using h2
   have vz:V (ζ*α):=B.V_r vξ;by_cases hC:RD (q₁*q₂) N₀
   ·obtain⟨κ,hκ⟩:=hC;have h7:q₁*q₂*(q₁*q₂)*(q₁*q₂)*α≠0:=by
     intro h;apply h2;rw[hκ];simp only[QA]at h ⊢;rw[h,mul_zero]
    have v7:V (q₁*q₂*(q₁*q₂)*(q₁*q₂)):=B.YL hα.1 h7;rw[h5,QA]at v7;refine hG.ex.D22 α (q₁*q₂) ζ (q₁*q₂) vz (B.V_r v7) v2 v3 n1 n2 ?_ ?_
    ·rintro⟨κ,h⟩;apply n2;have h8:q₁*q₂*κ*ζ=α*ζ:=by rw[QA,←h,h5]
     exact⟨κ,(R.YE h8 (h8▸h5▸B.YU v3)).symm⟩
    ·rintro⟨κ,h⟩;apply n1;have h8:q₁*q₂*(q₁*q₂)=α*κ*(q₁*q₂):=by
      rw[h5]
      conv_lhs=>rw[h]
      rw[QA α]
     exact⟨κ,R.YE h8 (B.YU v3)⟩
   ·refine hG.ex.D22 α (q₁*q₂) N₀ (q₁*q₂) (B.YL (J5 R hα.1 (B.YU vz)) h6)
     (B.YL (b:=q₁*q₂*α) (J5 R hα.1 (B.YU v2)) (by rwa [←QA])) v2 v3 n1 n2 ?_ hC
    rintro⟨κ,h⟩;apply h2
    have:N₀*(q₁*q₂)*(q₁*q₂)*α=N₀*κ*(N₀*(q₁*q₂)*α):=by
     conv_lhs=>rw[QA N₀,h]
     rw[show N₀*(κ*N₀*(κ*N₀))*α=N₀*κ*(N₀*(κ*N₀)*α) by simp only[QA],←h]
    rw[this,h1,mul_zero]
  ·obtain⟨f,hf,ξf⟩:=R.Y3 (QC hξ0);have af:α*f=α:=by
    refine Y6 R hf (B.YU v1) ?_;rw[hξ,QA,ξf]
   refine hG.ex.E6b q₁ q₂ q₂ q₁ α ξ hq₂ hq₂ hq₁ hξN (by simpa only[QA]using v3) v2 (B.V_r vξ)
    ⟨f,hf,af,ξf⟩ n1 n3 ?_ hB
   rintro⟨ζ,h⟩;apply n2;have h8:q₁*q₂*ζ*ξ=α*ξ:=by rw[QA,←h,←QA,hξ]
   exact⟨ζ,(R.YE h8 (h8▸hξ0)).symm⟩
 ·refine hG.ex.E7d α q₁ q₂ α q₂ q₁ α hq₂ hα.1 hq₂ hq₁ v2 (by simpa only[QA]using v1) (B.V_r v2)
   ⟨e,he,eq1,ea⟩ h3 n3 h3 (by simpa only[QA]using hA) n3
open MulOpposite in
theorem VG (hG:Good R V){β p N₀:S}(hβ:R.Q9 β)(hp:R.N p)(hN:R.N N₀)
  (h1:β*p*N₀=0)(h2:β*p*p*N₀≠0)(h3:¬RD β (β*p)):False:=by
 refine NT (R:=R.op) hG.op (α:=QX β) (q:=QX p) (N₀:=QX N₀)
  (L2.2 hβ) hp hN ?_ ?_ ?_
 ·refine unop_injective ?_;simpa only[unop_mul,unop_op,unop_zero,QA]using h1
 ·intro h;apply h2;simpa only[unop_mul,unop_op,unop_zero,QA]using congrArg unop h
 ·rw[YS];exact h3
theorem WP (hG:Good R V){α β M p q:S}(hα:R.Q9 α)(hβ:R.Q9 β)(hM:R.N M)(hp:R.N p)
  (hq:R.N q)(h0:β*M*α=0)(h1:β*p*M*α≠0)(h2:p*M=M*q):False:=by
 have B:=hG.base;have h1':β*M*q*α≠0:=by rwa [QA β,←h2,←QA]
 have s1:¬LD α (q*α):=by
  rintro⟨x,h⟩;apply h1';rw[QA,h,←QA,h0,zero_mul]
 have s2:¬RD β (β*p):=by
  rintro⟨x,h⟩;apply h1;rw[h,QA x,QA x,h0,mul_zero]
 have vβp:V (β*p):=B.YL (b:=M*α) (JB R hM fun h=>h1 (by rw[QA,h,mul_zero]))
  (by rwa [←QA])
 have nβp:R.N (β*p):=JB R hβ.1 (B.YU vβp);have vMα:V (M*α):=B.YQ nβp (by rwa [←QA])
 have qα0:q*α≠0:=fun h=>h1' (by rw[QA,h,mul_zero])
 have vβM:V (β*M):=B.YL (b:=q*α) (JB R hq qα0) (by rwa [←QA])
 have vMqα:V (M*q*α):=B.YQ hβ.1 (by simpa only[QA]using h1')
 have vMq:=B.V_l vMqα;have vq:=B.V_r vMq;have a0:=B.YU (B.V_r vMα);have b0:=B.YU (B.V_l vβM);have nαq:¬LD α q:=fun h=>s1 (h.mr α);have nqα:¬LD q α:=fun h=>nαq (by rw[←hα.ld a0 hq h];exact LD.rfl' R a0)
 have nβp':¬RD β p:=fun h=>s2 (h.ml β);have nqβM:¬RD q (β*M):=by
  rintro⟨ζ,h⟩;by_cases hζ:R.N ζ
  ·exact NT hG hα hq hζ (by rw[←h,h0]) (by rwa [←h]) s1
  ·rw[R.id_mul hζ (h▸B.YU vβM)]at h;exact qα0 (by rw[←h,h0])
 by_cases c1:RD M q
 ·obtain⟨κ,rfl⟩:=c1;have hpκ:p=M*κ:=R.YE (h2.trans (QA _ _ _).symm) (h2▸B.YU vMq);subst hpκ;by_cases hκ:R.N κ
  ·refine hG.ex.D5ii M β κ α M hM hM vβM (by rwa [QA]) vMα nβp' ?_ nαq ?_
   ·intro h
    have:=hβ.rd b0 hκ h
    subst this;exact nβp' (RD.self _ _)
   ·intro h
    have:=hα.ld a0 hκ h
    subst this;exact nαq (LD.self _ _)
  ·have e1:κ*M=M:=R.id_mul hκ (B.YU vq);rw[e1]at h1' s1;exact NT hG hα hM hβ.1 h0 h1' s1
 have nMp:¬LD M p:=by
  rintro⟨κ,rfl⟩;rw[QA]at h2;exact c1 ⟨κ,(R.YH h2 (h2▸B.YU vMq)).symm⟩
 obtain⟨e,he,pe,eM⟩:=mid R (h2▸B.YU vMq:p*M≠0);have ep:e*p=p:=by
  refine YX R he (h2▸B.YU vMq) ?_;rw[h2,←QA,eM]
 have βe:β*e=β:=YV R he (B.YU vβM) eM;obtain⟨f,hf,Mf,fα⟩:=mid R (B.YU vMα);have fq:f*q=q:=YR R hf (B.YU vMq) Mf;have qf:q*f=q:=YV R hf qα0 fα;obtain⟨p₁,c₁,hp₁,hc₁,rfl⟩:∃x y,R.N x∧R.Q9 y∧p=x*y:=by
  rcases B.first hp (QB (h2▸B.YU vMq:p*M≠0))with h|⟨x,y,h⟩
  ·exact(B.K7 h he ep pe).elim
  ·exact⟨x,y,h⟩
 have p0:p₁*c₁≠0:=QB (h2▸B.YU vMq:p₁*c₁*M≠0);have c0:c₁≠0:=QC p0;have nc₁β:¬RD c₁ β:=by
  intro h
  have:=hβ.rd b0 hc₁.1 h
  subst this;exact nβp' (RD.self _ _)
 by_cases c2:LD p₁ M
 swap
 ·exact hG.ex.E7c β p₁ c₁ β M q α hβ.1 (by rwa [QA]) (B.V_l vβM) vβM vq (B.V_r vMα)
   ⟨e,he,Y6 R he p0 pe,βe⟩ ⟨f,hf,Mf,qf⟩ ⟨f,hf,fq,fα⟩ (by rwa [QA]) nc₁β c2 nMp c1 nqβM
   nqα nαq
 obtain⟨κ,rfl⟩:=c2;have M0:p₁*κ≠0:=B.YU (B.V_l vMα);have hκ:R.N κ:=by
  by_contra h;rw[R.mul_id h M0]at nMp;exact nMp (LD.self _ _)
 have h3:c₁*(p₁*κ)=κ*q:=by
  simp only[QA]at h2;refine R.YH h2 ?_;rw[h2];simpa only[QA]using B.YU vMq
 by_cases c3:LD c₁ κ
 ·obtain⟨κ₂,rfl⟩:=c3;refine VG hG (N₀:=κ₂*α) hβ hp ?_ ?_ ?_ s2
  ·exact J5 R hα.1 (QC (a:=p₁*c₁) (by simpa only[QA]using B.YU vMα))
  ·simpa only[QA]using h0
  ·simpa only[QA]using h1
 by_cases c4:LD κ (c₁*p₁)
 swap
 ·refine hG.ex.D5ii p₁ β c₁ κ p₁ hp₁ hp₁ (B.V_l (b:=c₁) (by rwa [QA])) ?_ (B.V_l vMα) nβp' nc₁β c4 c3
  refine B.V_l (b:=κ) ?_;rw[←h2]at vMq;simpa only[QA]using vMq
 obtain⟨η,h4⟩:=c4;have κη0:κ*q≠0:=QC (a:=p₁) (by simpa only[QA]using B.YU vMq)
 have h5:q=η*κ:=by
  refine R.YH (a:=κ) ?_ κη0;rw[←h3,←QA,h4,QA]
 have κη1:κ*η≠0:=by
  intro h;apply κη0;rw[h5,←QA,h,zero_mul]
 have hη:R.N η:=by
  by_contra h;rw[R.mul_id h κη1]at h4;exact c3 ⟨p₁,h4.symm⟩
 refine hG.ex.D5ii κ (β*p₁) η α κ hκ hκ (by rwa [QA]) ?_ (B.V_r (a:=p₁) (by rwa [←QA])) ?_ ?_
  (h5▸nαq) ?_
 ·rw[QA,←h5];exact B.V_r (a:=p₁) (by rwa [←QA])
 ·rintro⟨ζ,h⟩;rw[←h4,←QA]at h;have h6:=R.YE h (h4▸κη1)
  have:=hc₁.rd c0 hβ.1 ⟨ζ,h6⟩
  subst this;exact nβp' (RD.self _ _)
 ·rintro⟨ζ,h⟩;apply nqβM;exact⟨ζ,by rw[h5,←QA,←QA,h]⟩
 ·intro h
  have:=hα.ld a0 hη h
  subst this;exact nαq (h5▸LD.self _ _)
theorem ZE (hG:Good R V):T0 R V:=by
 intro z E hz _ hE hl hr;have B:=hG.base;have key:∀β M α,R.Q9 β→ R.N M→ R.Q9 α→ E β (M*α)→ E (β*M) α→ False:=by
  intro β M α hβ hM hα h1 h2;obtain⟨-,-,-,-,h3,p,hp,h4⟩:=hE _ _ h1;obtain⟨-,-,-,-,-,q,hq,h5⟩:=hE _ _ h2;rw[←QA]at h3 h4;refine WP hG hα hβ hM hp hq h3 (h4▸hz) ?_;have h6:β*(p*M)*α=β*(M*q)*α:=by
   simp only[QA]at h4 h5 ⊢;rw[h4,h5]
  have h7:β*(p*M)*α≠0:=by
   simp only[QA]at h4 ⊢;rwa [h4]
  exact R.YH (R.YE h6 h7) (QB h7)
 intro ρ σ h;obtain⟨hρ,hσ,hρ0,hσ0,-⟩:=hE _ _ h;rcases B.last hρ hρ0 with h1|⟨β,ρ',hβ,hρ',rfl⟩
 ·rcases B.first hσ hσ0 with h2|⟨σ',α,hσ',hα,rfl⟩
  ·exact⟨h1,h2⟩
  ·exact(key ρ σ' α h1 hσ' hα h (hr _ _ _ hσ' hα.1 hσ0 h).2).elim
 ·obtain⟨h3,h4⟩:=hl _ _ _ hβ.1 hρ' hρ0 h;rcases B.first hσ hσ0 with h2|⟨σ',α,hσ',hα,rfl⟩
  ·exact(key β ρ' σ hβ hρ' h2 h4 h).elim
  ·rw[←QA]at h3 h4;exact(key β (ρ'*σ') α hβ (R.N_mul hρ' hσ' (QB h3)) hα h4
    (hr _ _ _ (R.N_mul hρ' hσ' (QB h3)) hα.1 h3 h4).2).elim
end TZero
end Ray
namespace Ray
section D1
variable {S:Type} [SemigroupWithZero S]{R:Ray S}{V:S→ Prop}
def ND (R:Ray S)(μ:S):Prop :=∃s,R.N s∧((R.Cdm s μ∧s*μ≠0)∨(R.Dmn s μ∧μ*s≠0))
theorem ND.of {R:Ray S}{μ:S}(h:∃e s,¬R.N e∧R.N s∧e*s=s∧s*e=s∧(s*μ≠0∨μ*s≠0)) :
  ND R μ:=by
 obtain⟨e,s,he,hs,h1,h2,h|h⟩:=h
 ·exact⟨s,hs,Or.inl ⟨⟨e,he,h1,YR R he h h2⟩,h⟩⟩
 ·exact⟨s,hs,Or.inr ⟨⟨e,he,h2,YV R he h h1⟩,h⟩⟩
structure Ct (R:Ray S)(V:S→ Prop)(α γ β δ:S):Prop where
 aα:R.Q9 α
 aβ:R.Q9 β
 nγ:R.N γ
 nδ:R.N δ
 eq:α*γ=β*δ
 v:V (α*γ)
 nl:¬R.YD (α,γ) (β,δ)
theorem Ct.symm {α γ β δ:S}(h:Ct R V α γ β δ):Ct R V β δ α γ :=⟨h.aβ,h.aα,h.nδ,h.nγ,h.eq.symm,h.eq▸h.v,fun h'=>h.nl h'.symm⟩
namespace Ct
variable {α γ β δ:S}(h:Ct R V α γ β δ)(H:YI R V)
include h H
theorem ne:α*γ≠0:=H.V0 _ h.v
theorem α0:α≠0:=QB (h.ne H)
theorem γ0:γ≠0:=QC (h.ne H)
theorem β0:β≠0:=h.symm.α0 H
theorem δ0:δ≠0:=h.symm.γ0 H
theorem αβ:α≠β:=by
 rintro rfl;exact h.nl (R.YH h.eq (h.ne H)▸Relation.EqvGen.refl _)
theorem lαβ:¬LD α β:=fun h'=>h.αβ H (h.aβ.ld (h.β0 H) h.aα.1 h').symm
theorem lβα:¬LD β α:=h.symm.lαβ H
theorem rγδ:¬RD γ δ:=by
 rintro⟨g,rfl⟩;have h1:α*γ=β*g*γ:=by rw[h.eq,QA]
 exact h.lβα H ⟨g,R.YE h1 (h.ne H)⟩
theorem rδγ:¬RD δ γ:=h.symm.rγδ H
omit h H in
theorem cod (h:Ct R V α γ β δ)(H:YI R V):∃e,¬R.N e∧e*α=α∧e*β=β :=KW h.eq (h.ne H)
end Ct
theorem UV (H:YI R V){r c e ψ k g μ:S}(hc:R.Q9 c)(he:R.Q9 e)(hr:R.N r)
  (hd:¬LD e r)(h:r*c=e*ψ)(hk:c*k=μ)(hg:e*g=μ)(h0:r*μ≠0)(nk:R.N k)
  (hrr:∀w,R.N w→ r*r*w=0)(hct:∀ξ,r*μ≠μ*(ξ*k)) :
  ¬RD c ψ∧¬RD ψ c∧¬LD ψ g∧¬LD g ψ∧V ψ∧R.Dmn c ψ∧R.Cdm ψ g:=by
 have h1:r*c*k≠0:=by rwa [QA,hk]
 have h2:r*c≠0:=QB h1;have hc0:c≠0:=QC h2;have hrc:V (r*c):=H.YL nk h1;refine⟨?_,?_,?_,?_,H.V_r (h▸hrc),J8 h h2,?_⟩
 ·rintro⟨ξ,rfl⟩;rw[←QA]at h;exact hd ⟨ξ,R.YE h h2⟩
 ·intro h';by_cases hN:R.N ψ
  ·have:=hc.rd hc0 hN h'
   subst this;exact hd ⟨_,(R.YE h h2).trans (R.Y3 (QB (h▸h2))).choose_spec.2.symm⟩
  ·rw[R.mul_id hN (h▸h2)]at h;exact he.2 r c hr hc.1 h.symm
 ·rintro⟨ξ,rfl⟩;have h3:μ=r*(c*ξ):=by rw[←hg,←QA,←h,QA]
  have h4:r*r*(c*ξ)=r*μ:=by rw[QA,←h3]
  apply h0;rw[←h4];refine hrr _ (JB R hc.1 fun h5=>h0 ?_);rw[h3,h5,mul_zero,mul_zero]
 ·rintro⟨ξ,rfl⟩;refine hct ξ ?_;rw[←hk,←QA,h,←QA e g ξ,hg,←hk];simp only[QA]
 ·obtain⟨f,hf,h3,h4⟩:=mid R (h▸h2:e*ψ≠0);exact⟨f,hf,h4,YR R hf (hg▸QC h0) h3⟩
theorem F1 (G:Good R V){α γ β δ r:S}(h:Ct R V α γ β δ)(hr:R.YZ r)(hc:R.Cdm r α)
  (h0:r*(α*γ)≠0):LD α r∨LD β r∨(∃ξ,r*(α*γ)=α*γ*(ξ*γ)) ∨
   ∃ξ,r*(α*γ)=α*γ*(ξ*δ):=by
 have H:=G.base;have E:=G.ex;by_contra hcon;simp only[not_or,not_exists]at hcon;obtain⟨hα,hβ,c1,c2⟩:=hcon;have h0':r*(β*δ)≠0:=h.eq▸h0;have hrα:r*α*γ≠0:=by rwa [QA]
 have hrβ:r*β*δ≠0:=by rwa [QA]
 have vα:V (r*α):=H.YL h.nγ hrα;have vβ:V (r*β):=H.YL h.nδ hrβ;obtain⟨e,he,e1,e2⟩:=h.cod H;obtain⟨e',he',e3,e4⟩:=hc;have ee:e'=e:=by
  have h5:e'*e*α≠0:=by rw[QA,e1,e4];exact h.α0 H
  rw[←R.mul_id he (QB h5),R.id_mul he' (QB h5)]
 subst ee;have r0:r≠0:=hr.2.1;have rN:R.N r:=hr.1;have rα:¬LD r α:=fun h'=>hα (by
  rw[h.aα.ld (h.α0 H) rN h'];exact LD.rfl' R r0)
 have rβ:¬LD r β:=fun h'=>hβ (by
  rw[h.aβ.ld (h.β0 H) rN h'];exact LD.rfl' R r0)
 have hrr:∀w,R.N w→ r*r*w=0:=by
  intro w hw;by_cases h1:V (r*r)
  ·exact(E.D31 α β r r rN vα vβ h1 (h.lαβ H) (h.lβα H) hα rα hβ rβ).elim
  ·by_cases h2:r*r=0
   ·rw[h2,zero_mul]
   ·exact(H.Vs _ w h2 h1 hw).1
 have A:∀e ψ g,R.Q9 e→ ¬LD e r→ r*α=e*ψ→ e*g=α*γ→ _:=fun e ψ g h1 h2 h3 h4 =>
  UV H h.aα h1 rN h2 h3 rfl h4 h0 h.nγ hrr c1
 have B:∀e ψ g,R.Q9 e→ ¬LD e r→ r*β=e*ψ→ e*g=α*γ→ _:=fun e ψ g h1 h2 h3 h4 =>
  UV H h.aβ h1 rN h2 h3 h.eq.symm h4 h0 h.nδ hrr c2
 have dγδ:R.Dmn γ δ:=J8 h.eq (h.ne H);have vγ:V γ:=H.V_r h.v;have vδ:V δ:=H.V_r (h.eq▸h.v);have cdm:∀{a b:S},R.Cdm a b→ R.Cdm b a:=fun⟨e,h,h1,h2⟩=>⟨e,h,h2,h1⟩;have dmn:∀{a b:S},R.Dmn a b→ R.Dmn b a:=fun⟨e,h,h1,h2⟩=>⟨e,h,h2,h1⟩;have cαβ:R.Cdm α β:=⟨e',he,e1,e2⟩;obtain⟨p,q,hp,hq,rfl⟩:∃p q,R.Q9 p∧R.N q∧r=p*q:=by
  rcases H.last rN r0 with h1|h1
  ·exact(hr.LZ H h1).elim
  ·exact h1
 have p0:p≠0:=QB r0;have ep:e'*p=p:=YX R he r0 e3;have pα:¬LD p α:=fun h'=>hα (by rw[h.aα.ld (h.α0 H) hp.1 h'];exact LD.self _ _)
 have pβ:¬LD p β:=fun h'=>hβ (by rw[h.aβ.ld (h.β0 H) hp.1 h'];exact LD.self _ _)
 have one:∀{α β:S} (ψ g:S),R.Q9 α→ R.Q9 β→ ¬LD α β→ ¬LD β α→ ¬LD p α→ ¬LD p β → e'*α=α→ e'*β=β→ V α→ V β→ V g → V (p*q*β)→ ¬LD α (p*q*β)→ ¬LD β (p*q*β) → (¬RD α ψ∧¬RD ψ α∧¬LD ψ g∧¬LD g ψ∧V ψ∧R.Dmn α ψ∧R.Cdm ψ g)→ False:=by
  intro α β ψ g aα aβ lαβ lβα pα pβ e1 e2 vα vβ vg v1 h1 h2 ⟨a1,a2,a3,a4,a5,a6,a7⟩;exact E.E7a β p q β α ψ g hq aβ.1 vβ v1 vα a5 vg ⟨e',he,e2,ep⟩ ⟨e',he,ep,e1⟩ a6 a7 h2 lβα pβ pα lαβ h1
   a1 a2 a3 a4
 have Vα:V α:=H.V_l h.v;have Vβ:V β:=H.V_l (h.eq▸h.v);have cr:R.Cdm (p*q) α:=⟨e',he,e3,e1⟩;have cr':R.Cdm (p*q) β:=⟨e',he,e3,e2⟩;by_cases hA:LD α (p*q*α)∨LD β (p*q*α)
 ·by_cases hB:LD α (p*q*β)∨LD β (p*q*β)
  ·rcases hA with⟨ψ,h1⟩|⟨ψ,h1⟩ <;> rcases hB with⟨φ,h2⟩|⟨φ,h2⟩
   ·
    obtain⟨a1,a2,-,-,a5,a6,-⟩:=A α ψ γ h.aα hα h1 rfl;obtain⟨b1,b2,-,-,b5,b6,-⟩:=B α φ γ h.aα hα h2 rfl;have l1:¬LD φ ψ:=by
     rintro⟨ξ,rfl⟩
     have:p*q*α=p*q*(β*ξ):=by rw[h1,←QA,←h2,QA]
     exact h.lβα H ⟨ξ,R.YH this (H.V0 _ vα)⟩
    have l2:¬LD ψ φ:=by
     rintro⟨ξ,rfl⟩
     have:p*q*β=p*q*(α*ξ):=by rw[h2,←QA,←h1,QA]
     exact h.lαβ H ⟨ξ,R.YH this (H.V0 _ vβ)⟩
    obtain⟨f,hf,f1,f2⟩:=mid R (h1▸H.V0 _ vα:α*ψ≠0);exact E.C4 α β φ ψ Vα Vβ b5 a5 cαβ b6 ⟨f,hf,YR R hf (h2▸H.V0 _ vβ) f1,f2⟩ (dmn a6)
     (h.lαβ H) (h.lβα H) b1 b2 l1 l2 a2 a1
   ·
    obtain⟨a1,a2,a3,a4,a5,a6,a7⟩:=A α ψ γ h.aα hα h1 rfl;obtain⟨b1,b2,b3,b4,b5,b6,b7⟩:=B β φ δ h.aβ hβ h2 h.eq.symm;exact E.C6 α β φ δ γ ψ Vα Vβ b5 vδ vγ a5 cαβ b6 b7 (dmn dγδ) (cdm a7) (dmn a6)
     (h.lαβ H) (h.lβα H) b1 b2 b3 b4 (h.rδγ H) (h.rγδ H) a4 a3 a2 a1
   ·
    obtain⟨a1,a2,a3,a4,a5,a6,a7⟩:=A β ψ δ h.aβ hβ h1 h.eq.symm;obtain⟨b1,b2,b3,b4,b5,b6,b7⟩:=B α φ γ h.aα hα h2 rfl;exact E.C6 β α ψ δ γ φ Vβ Vα a5 vδ vγ b5 (cdm cαβ) a6 a7 (dmn dγδ) (cdm b7) (dmn b6)
     (h.lβα H) (h.lαβ H) a1 a2 a3 a4 (h.rδγ H) (h.rγδ H) b4 b3 b2 b1
   ·
    obtain⟨a1,a2,-,-,a5,a6,-⟩:=A β ψ δ h.aβ hβ h1 h.eq.symm;obtain⟨b1,b2,-,-,b5,b6,-⟩:=B β φ δ h.aβ hβ h2 h.eq.symm;have l1:¬LD φ ψ:=by
     rintro⟨ξ,rfl⟩
     have:p*q*α=p*q*(β*ξ):=by rw[h1,←QA,←h2,QA]
     exact h.lβα H ⟨ξ,R.YH this (H.V0 _ vα)⟩
    have l2:¬LD ψ φ:=by
     rintro⟨ξ,rfl⟩
     have:p*q*β=p*q*(α*ξ):=by rw[h2,←QA,←h1,QA]
     exact h.lαβ H ⟨ξ,R.YH this (H.V0 _ vβ)⟩
    obtain⟨f,hf,f1,f2⟩:=mid R (h1▸H.V0 _ vα:β*ψ≠0);exact E.C4 α β φ ψ Vα Vβ b5 a5 cαβ b6 ⟨f,hf,YR R hf (h2▸H.V0 _ vβ) f1,f2⟩ (dmn a6)
     (h.lαβ H) (h.lβα H) b1 b2 l1 l2 a2 a1
  ·rw[not_or]at hB;rcases hA with⟨ψ,h1⟩|⟨ψ,h1⟩
   ·exact one ψ γ h.aα h.aβ (h.lαβ H) (h.lβα H) pα pβ e1 e2 Vα Vβ vγ vβ hB.1 hB.2
     (A α ψ γ h.aα hα h1 rfl)
   ·exact one ψ δ h.aα h.aβ (h.lαβ H) (h.lβα H) pα pβ e1 e2 Vα Vβ vδ vβ hB.1 hB.2
     (A β ψ δ h.aβ hβ h1 h.eq.symm)
 ·rw[not_or]at hA;by_cases hB:LD α (p*q*β)∨LD β (p*q*β)
  ·rcases hB with⟨ψ,h1⟩|⟨ψ,h1⟩
   ·exact one ψ γ h.aβ h.aα (h.lβα H) (h.lαβ H) pβ pα e2 e1 Vβ Vα vγ vα hA.2 hA.1
     (B α ψ γ h.aα hα h1 rfl)
   ·exact one ψ δ h.aβ h.aα (h.lβα H) (h.lαβ H) pβ pα e2 e1 Vβ Vα vδ vα hA.2 hA.1
     (B β ψ δ h.aβ hβ h1 h.eq.symm)
  ·rw[not_or]at hB;exact E.D5i α β (p*q) α β vα vβ Vα Vβ cr cr' (h.lαβ H) (h.lβα H) hA.1 hB.1 hA.2 hB.2
    (h.lαβ H) (h.lβα H) rα rβ
structure CtL (R:Ray S)(V:S→ Prop)(α γ β δ r:S):Prop extends Ct R V α γ β δ where
 gen:R.YZ r
 cd:R.Cdm r α
 ne':r*(α*γ)≠0
 ld:LD α r
theorem Ct.firsts (H:YI R V){α γ β δ:S}(h:Ct R V α γ β δ):∃q s q' s',Ct R.op (fun a=>V a.unop)
  (QX s) (QX q) (QX s') (QX q')∧q*s=α*γ ∧q'*s'=α*γ∧RD s γ∧RD s' δ∧R.YD (α,γ) (q,s)∧R.YD (β,δ) (q',s'):=by
 have key:∀{α γ:S},R.N α→ R.N γ→ α*γ≠0→ ∃q s,R.N q∧R.Q9 s∧q*s=α*γ∧RD s γ ∧R.YD (α,γ) (q,s):=by
  intro α γ hα hγ h0;rcases H.first hγ (QC h0)with h1|⟨x,s,hx,hs,rfl⟩
  ·exact⟨α,γ,hα,h1,rfl,RD.rfl' R (QC h0),Relation.EqvGen.refl _⟩
  ·have h4:α*x*s≠0:=by rwa [QA]
   exact⟨α*x,s,R.N_mul hα hx (QB h4),hs,QA _ _ _,RD.self _ _,R.JE hα hx hs.1⟩
 obtain⟨q,s,hq,hs,e1,d1,l1⟩:=key h.aα.1 h.nγ (h.ne H);obtain⟨q',s',hq',hs',e2,d2,l2⟩:=key h.aβ.1 h.nδ (h.symm.ne H);refine⟨q,s,q',s',⟨L2.2 hs,L2.2 hs',hq,hq',?_,?_,fun hl=>h.nl ?_⟩,e1,e2.trans h.eq.symm,d1,d2,l1,l2⟩
 ·exact congrArg QX (e1.trans (h.eq.trans e2.symm))
 ·change V (q*s);rw[e1];exact h.v
 ·have h5:=TF hl;have h6:R.YD (q,s) (q',s'):=by
   have:∀p p':(S × S),R.op.op.YD (QX (QX p.1),QX (QX p.2))
     (QX (QX p'.1),QX (QX p'.2))→ R.YD p p':=by
    intro p p' hp
    have:∀P P':(Sᵐᵒᵖᵐᵒᵖ × Sᵐᵒᵖᵐᵒᵖ),R.op.op.YD P P' → R.YD (P.1.unop.unop,P.2.unop.unop) (P'.1.unop.unop,P'.2.unop.unop):=by
     intro P P' hP
     induction hP with
     | rel P Q h =>
      obtain⟨a,b,c,ha,hb,hc,rfl,rfl⟩:=h;exact R.JE (a:=a.unop.unop) (b:=b.unop.unop) (c:=c.unop.unop) ha hb hc
     | refl p=>exact Relation.EqvGen.refl _
     | symm p q _ ih=>exact ih.symm
     | trans p q r _ _ ih₁ ih₂=>exact ih₁.trans _ _ _ ih₂
    exact this _ _ hp
   exact this _ _ h5
  exact(l1.trans _ _ _ h6).trans _ _ _ l2.symm
theorem Z2 (G:Good R V){α γ β δ:S}(h:Ct R V α γ β δ)(hn:ND R (α*γ)) :
  (∃r,CtL R V α γ β δ r)∨(∃r,CtL R V β δ α γ r) ∨
  ∃q s q' s' t,q*s=α*γ∧q'*s'=α*γ∧RD s γ∧RD s' δ ∧R.YD (α,γ) (q,s)∧R.YD (β,δ) (q',s') ∧(CtL R.op (fun a=>V a.unop) (QX s) (QX q) (QX s')
     (QX q') (QX t) ∨
    CtL R.op (fun a=>V a.unop) (QX s') (QX q') (QX s)
     (QX q) (QX t)):=by
 have H:=G.base;have h0:=h.ne H;obtain⟨e,he,e1,e2⟩:=h.cod H;obtain⟨f,hf,f1,f2⟩:R.Dmn γ δ:=J8 h.eq h0;obtain⟨q,s,q',s',hc,q1,q2,d1,d2,l1,l2⟩:=h.firsts H;have hs0:s≠0:=QC (q1▸h0);have hs0':s'≠0:=QC (q2▸h0);have fs:s*f=s:=Y6 R hf (q1▸h0) (by rw[q1,QA,f1])
 have fs':s'*f=s':=Y6 R hf (q2▸h0) (by rw[q2,h.eq,QA,f2])
 have eμ:e*(α*γ)=α*γ:=by rw[←QA,e1]
 have μf:α*γ*f=α*γ:=by rw[QA,f1]
 have L:∀r,R.YZ r→ e*r=r→ r*(α*γ)≠0 → (∃r,CtL R V α γ β δ r)∨(∃r,CtL R V β δ α γ r) ∨
    ∃ζ,r*(α*γ)=α*γ*ζ∧(RD s ζ∨RD s' ζ):=by
  intro r hr h1 h2;have c:R.Cdm r α:=⟨e,he,h1,e1⟩;have c':R.Cdm r β:=⟨e,he,h1,e2⟩;rcases F1 G h hr c h2 with h3|h3|⟨ξ,h3⟩|⟨ξ,h3⟩
  ·exact Or.inl ⟨r,⟨h,hr,c,h2,h3⟩⟩
  ·exact Or.inr (Or.inl ⟨r,⟨h.symm,hr,c',h.eq▸h2,h3⟩⟩)
  ·exact Or.inr (Or.inr ⟨_,h3,Or.inl (d1.ml ξ)⟩)
  ·exact Or.inr (Or.inr ⟨_,h3,Or.inr (d2.ml ξ)⟩)
 have K:∀t,R.YZ t→ t*f=t→ α*γ*t≠0 → (CtL R.op (fun a=>V a.unop) (QX s) (QX q) (QX s')
     (QX q') (QX t) ∨
    CtL R.op (fun a=>V a.unop) (QX s') (QX q') (QX s)
     (QX q) (QX t))∨∃ζ,α*γ*t=ζ*(α*γ):=by
  intro t ht h1 h2;have c:R.op.Cdm (QX t) (QX s):=Y5.2 ⟨f,hf,h1,fs⟩;have c':R.op.Cdm (QX t) (QX s'):=Y5.2 ⟨f,hf,h1,fs'⟩;have ht':R.op.YZ (QX t):=L5.2 ht;have h2':QX t*(QX s*QX q)≠0:=by
   intro h3
   have:q*s*t=0:=congrArg QY h3
   exact h2 (by rw[←q1,this])
  have h2'':QX t*(QX s'*QX q')≠0:=by
   intro h3
   have:q'*s'*t=0:=congrArg QY h3
   exact h2 (by rw[←q2,this])
  rcases F1 G.op hc ht' c h2' with h3|h3|⟨ξ,h3⟩|⟨ξ,h3⟩
  ·exact Or.inl (Or.inl ⟨hc,ht',c,h2',h3⟩)
  ·exact Or.inl (Or.inr ⟨hc.symm,ht',c',h2'',h3⟩)
  ·have:q*s*t=q*ξ.unop*(q*s):=congrArg QY h3
   exact Or.inr ⟨q*ξ.unop,by rw[←q1,this]⟩
  ·have:q*s*t=q'*ξ.unop*(q*s):=congrArg QY h3
   exact Or.inr ⟨q'*ξ.unop,by rw[←q1,this]⟩
 have K':∀t,R.YZ t→ t*f=t→ α*γ*t≠0→ _:=fun t a b c=>K t a b c;have fin:∀{P:Prop} t,(CtL R.op (fun a=>V a.unop) (QX s) (QX q) (QX s')
     (QX q') (QX t) ∨
    CtL R.op (fun a=>V a.unop) (QX s') (QX q') (QX s)
     (QX q) (QX t))→ P ∨
   ∃q s q' s' t,q*s=α*γ∧q'*s'=α*γ∧RD s γ∧RD s' δ ∧R.YD (α,γ) (q,s)∧R.YD (β,δ) (q',s') ∧(CtL R.op (fun a=>V a.unop) (QX s) (QX q) (QX s')
     (QX q') (QX t) ∨
    CtL R.op (fun a=>V a.unop) (QX s') (QX q') (QX s)
     (QX q) (QX t)) :=fun t h=>Or.inr ⟨q,s,q',s',t,q1,q2,d1,d2,l1,l2,h⟩
 have hN:R.N (α*γ):=R.N_mul h.aα.1 h.nγ h0;have both:∀r,R.YZ r→ e*r=r→ r*(α*γ)≠0 → (∃r,CtL R V α γ β δ r)∨(∃r,CtL R V β δ α γ r)∨∃t,(CtL R.op (fun a=>V a.unop) (QX s) (QX q) (QX s')
     (QX q') (QX t) ∨
    CtL R.op (fun a=>V a.unop) (QX s') (QX q') (QX s)
     (QX q) (QX t)):=by
  intro r hr h1 h2;rcases L r hr h1 h2 with h3|h3|⟨ζ,h3,h4⟩
  ·exact Or.inl h3
  ·exact Or.inr (Or.inl h3)
  refine Or.inr (Or.inr ?_);have h5:α*γ*ζ≠0:=h3▸h2;have ζ0:=QC h5;have ζN:R.N ζ:=by
   by_contra h6;rw[R.mul_id h6 h5]at h3;exact H.PI h3.symm h0 hN hr.1
  have fζ:f*ζ=ζ:=YR R hf h5 μf;have ζf:ζ*f=ζ:=Y6 R hf h5 (by rw[←h3,QA,μf])
  obtain⟨t,ht,t1,t2,h6⟩:=H.KR ζ0 ζN hf fζ ζf;have hμt:α*γ*t≠0:=by
   rcases h6 with rfl|⟨⟨k,rfl⟩,-⟩
   ·exact h5
   ·rw[←QA]at h5;exact QB h5
  rcases K t ht t2 hμt with h7|⟨ζ',h7⟩
  ·exact⟨t,h7⟩
  have h8:ζ'*(α*γ)≠0:=h7▸hμt;have ζN':R.N ζ':=by
   by_contra h6;rw[R.id_mul h6 h8]at h7;exact H.PJ h7.symm h0 hN ht.1
  have ζe:ζ'*e=ζ':=YV R he h8 eμ;have eζ:e*ζ'=ζ':=YX R he h8 (by rw[←h7,←QA,eμ])
  have h9:ζ=t:=by
   rcases h6 with h6|⟨⟨k,h6⟩,-⟩
   ·exact h6
   have k0:k≠0:=QC (h6▸ζ0);by_cases hk:R.N k
   ·exfalso;have h10:∃g,ζ'=g*r:=by
     rcases hr.dvd he h1 (QB h8) ζN' eζ ζe with h|⟨-,h⟩
     ·obtain⟨g,-,hg⟩:=R.Y9 hr.2.1;exact⟨g,h.trans hg.symm⟩
     ·exact h
    obtain⟨g,rfl⟩:=h10;refine H.nil (u:=g) (x:=α*γ*t) (v:=k) ?_ hμt (JB R hN hμt) (Or.inr hk)
    calc α*γ*t=g*(r*(α*γ)):=by rw[h7,QA]
     _=g*(α*γ*t)*k:=by rw[h3,h6,QA g,QA (α*γ) t k]
   ·rw[h6,R.mul_id hk (h6▸ζ0)]
  subst h9;have ht':R.op.YZ (QX ζ):=L5.2 ht;refine⟨ζ,?_⟩;rcases h4 with h4|h4
  ·refine Or.inl ⟨hc,ht',Y5.2 ⟨f,hf,ζf,fs⟩,fun h=>h5 ?_,YS.2 h4⟩
   have:q*s*ζ=0:=congrArg QY h
   rw[←q1,this]
  ·refine Or.inr ⟨hc.symm,ht',Y5.2 ⟨f,hf,ζf,fs'⟩,fun h=>h5 ?_,YS.2 h4⟩
   have:q'*s'*ζ=0:=congrArg QY h
   rw[←q2,this]
 have fin2:∀r,R.YZ r→ e*r=r→ r*(α*γ)≠0→ _:=fun r a b c=>both r a b c;obtain⟨u,uN,⟨⟨e',he',u1,u2⟩,hu⟩|⟨⟨e',he',u1,u2⟩,hu⟩⟩:=hn
 ·have ue:u*e'=u:=YV R he' hu u2;obtain⟨r,hr,r1,r2,h1⟩:=H.KR (QB hu) uN he' u1 ue;have h2:r*(α*γ)≠0:=by
   rcases h1 with rfl|⟨-,⟨k,rfl⟩⟩
   ·exact hu
   ·rw[QA]at hu;exact QC hu
  have r3:e*r=r:=by
   have h3:e*e'*(α*γ)≠0:=by rwa [QA,u2,eμ]
   have h4:e=e':=by rw[←R.mul_id he' (QB h3),R.id_mul he (QB h3)]
   rw[h4,r1]
  rcases both r hr r3 h2 with h3|h3|⟨t,h3⟩
  ·exact Or.inl h3
  ·exact Or.inr (Or.inl h3)
  ·exact Or.inr (fin t h3)
 ·have ue:e'*u=u:=YR R he' hu u2;obtain⟨t,ht,t1,t2,h1⟩:=H.KR (QC hu) uN he' ue u1;have h2:α*γ*t≠0:=by
   rcases h1 with rfl|⟨⟨k,rfl⟩,-⟩
   ·exact hu
   ·rw[←QA]at hu;exact QB hu
  have t3:t*f=t:=by
   have h3:α*γ*(f*e')≠0:=by rwa [←QA,μf,u2]
   have h4:f=e':=by rw[←R.mul_id he' (QC h3),R.id_mul hf (QC h3)]
   rw[h4,t2]
  rcases K t ht t3 h2 with h3|⟨ζ',h3⟩
  ·exact Or.inr (fin t h3)
  have h8:ζ'*(α*γ)≠0:=h3▸h2;have ζN':R.N ζ':=by
   by_contra h6;rw[R.id_mul h6 h8]at h3;exact H.PJ h3.symm h0 hN ht.1
  have ζe:ζ'*e=ζ':=YV R he h8 eμ;have eζ:e*ζ'=ζ':=YX R he h8 (by rw[←h3,←QA,eμ])
  obtain⟨r,hr,r1,r2,h5⟩:=H.KR (QB h8) ζN' he eζ ζe;have h6:r*(α*γ)≠0:=by
   rcases h5 with rfl|⟨-,⟨k,rfl⟩⟩
   ·exact h8
   ·rw[QA]at h8;exact QC h8
  rcases both r hr r1 h6 with h3|h3|⟨t,h3⟩
  ·exact Or.inl h3
  ·exact Or.inr (Or.inl h3)
  ·exact Or.inr (fin t h3)
theorem Z3 (G:Good R V){α γ β δ ω:S}(h:Ct R V α γ β δ)(h0:α*ω*(α*γ)≠0) :
  ¬LD β (α*ω):=by
 have H:=G.base;rintro⟨θ,hθ⟩;have h1:α*ω*α*γ≠0:=by rwa [QA]
 have h2:α*ω*β*δ≠0:=by rw[QA,←h.eq];exact h0
 have r1:=QB h1;have r2:=QB h2;have r0:=QB r1;refine G.ex.D22 α β ω θ (H.YQ h.aα.1 (by rwa [←QA])) (H.YQ h.aα.1 (by rwa [←QA]))
  (H.YQ h.aβ.1 (by rwa [←QA,←hθ])) (H.YQ h.aβ.1 (by rwa [←QA,←hθ]))
  (h.lαβ H) (h.lβα H) ?_ ?_
 ·rintro⟨g,rfl⟩;rw[←QA]at hθ;exact h.lβα H ⟨g,R.YE hθ r0⟩
 ·rintro⟨g,rfl⟩;rw[←QA]at hθ r0;exact h.lαβ H ⟨g,(R.YE hθ r0).symm⟩
theorem nobeta (H:YI R V){α γ β δ u k:S}(h:Ct R V α γ β δ)(aδ:R.Q9 δ)(hu:R.N u) :
  α*γ≠u*(β*k):=by
 intro h1;have h2:β*δ=u*β*k:=by rw[←h.eq,h1,QA]
 have h3:β*δ≠0:=h.symm.ne H;have h4:β*k≠0:=QC (h1▸h.ne H);have k0:k≠0:=QC h4;have c1:LD δ k→ False:=by
  rintro⟨g,rfl⟩;obtain⟨e,he,h5⟩:=R.Y3 (h.ne H);by_cases hg:R.N g
  ·exact H.nil (u:=u) (x:=α*γ) (v:=g) (by rw[h.eq,QA,QA,←h1,h.eq]) (h.ne H)
    (R.N_mul h.aα.1 h.nγ (h.ne H)) (Or.inl hu)
  ·exact H.nil (u:=u) (x:=α*γ) (v:=g) (by rw[h.eq,QA,QA,←h1,h.eq]) (h.ne H)
    (R.N_mul h.aα.1 h.nγ (h.ne H)) (Or.inl hu)
 have c2:RD δ k→ False:=by
  rintro⟨g,rfl⟩;rw[←QA]at h2;exact H.nil (R.YE h2 h3) (h.β0 H) h.aβ.1 (Or.inl hu)
 obtain⟨f,hf,f1,f2⟩:=mid R h3;have f3:f*k=k:=YR R hf h4 f1;have d:R.Dmn k δ:=by
  obtain⟨e,he,e1,e2⟩:R.Dmn δ k:=J8 h2 h3;exact⟨e,he,e2,e1⟩
 have hk:R.N k:=by
  by_contra hk;obtain⟨e,he,e1,e2⟩:=d;have e3:k=f:=by rw[←f3,R.mul_id hk (f3.symm▸k0)]
  have e4:k=e:=by rw[←e1,R.id_mul hk (e1.symm▸k0)]
  exact H.K7 aδ hk (e3▸f2) (e4▸e2)
 rcases H.par k0 (h.δ0 H) ⟨f,hf,f3,f2⟩ d with h5|h5|h5|h5
 ·exact c1 (aδ.ld (h.δ0 H) hk h5▸LD.rfl' R (h.δ0 H))
 ·exact c1 h5
 ·exact c1 (aδ.rd (h.δ0 H) hk h5▸LD.rfl' R (h.δ0 H))
 ·exact c2 h5
def pw (r e:S):ℕ→ S
 | 0=>e
 | k+1=>r*pw r e k
theorem TI {r e:S}(h1:e*r=r)(h2:r*e=r):∀k,r*pw r e k=pw r e k*r
 | 0=>h2.trans h1.symm
 | k+1=>by
  change r*(r*pw r e k)=r*pw r e k*r;rw[QA,←TI h1 h2 k]
theorem Z4 {r e:S}(h1:e*r=r)(he:e*e=e):∀k,e*pw r e k=pw r e k
 | 0=>he
 | k+1=>by
  change e*(r*pw r e k)=r*pw r e k;rw[←QA,h1]
theorem PP {r e:S}(he:e*e=e):∀k,pw r e k*e=pw r e k
 | 0=>he
 | k+1=>by
  change r*pw r e k*e=r*pw r e k;rw[QA,PP he k]
theorem ZF (R:Ray S){α ω e:S}(h1:e*α=α)(h0:α≠0):∀k,LD α (pw (α*ω) e k*α)
 | 0=>by
  change LD α (e*α);rw[h1];exact LD.rfl' R h0
 | k+1=>⟨ω*pw (α*ω) e k*α,by change α*ω*pw (α*ω) e k*α=_;simp only[QA]⟩
structure LS (R:Ray S)(V:S→ Prop)(α γ β δ ω e:S):Prop extends Ct R V α γ β δ where
 aδ:R.Q9 δ
 aω:R.Q9 ω
 he:¬R.N e
 e1:e*α=α
 e2:e*β=β
 e3:α*ω*e=α*ω
 ee:e*e=e
 h0:α*ω*(α*γ)≠0
namespace LS
variable {α γ β δ ω e:S}(G:Good R V)(h:LS R V α γ β δ ω e)
include G h
theorem V1:V (ω*β):=by
 have h2:α*ω*β*δ≠0:=by rw[QA,←h.eq];exact h.h0
 exact G.base.YQ h.aα.1 (by rw[←QA];exact QB h2)
theorem er:e*(α*ω)=α*ω:=by rw[←QA,h.e1]
theorem comm (k:ℕ):α*ω*pw (α*ω) e k=pw (α*ω) e k*(α*ω):=TI (h.er G) h.e3 k
theorem rN:R.N (α*ω):=R.N_mul h.aα.1 h.aω.1 (QB h.h0)
theorem pN {k:ℕ}(h1:pw (α*ω) e (k+1)≠0):R.N (pw (α*ω) e (k+1)):=JB R (h.rN G) h1
theorem lθβ (k:ℕ):¬LD (pw (α*ω) e k*α) β:=fun h' =>
 h.lαβ G.base ((ZF R h.e1 (h.α0 G.base) k).trans h')
theorem nb (k:ℕ):β≠pw (α*ω) e k:=fun h' =>
 G.base.K7 h.aβ h.he h.e2 (h'▸PP h.ee k)
theorem idc {k:ℕ}(h1:α*γ=pw (α*ω) e (k+2)):False:=by
 have H:=G.base;have h2:α*γ*(α*ω)≠0:=by
  have:=h.h0
  rwa [h1,h.comm G,←h1]at this
 have h3:α*γ*α≠0:=QB (by rwa [QA]:α*γ*α*ω≠0)
 have h4:pw (α*ω) e (k+1)≠0:=by
  have h3:=h.ne H;rw[h1]at h3;exact QC (h3:α*ω*pw (α*ω) e (k+1)≠0)
 have hθ:=h.pN G h4;have h5:α*γ=α*(ω*pw (α*ω) e (k+1)):=by
  rw[h1,←QA];rfl
 refine G.ex.D5ii α δ (pw (α*ω) e (k+1)) β ω h.aα.1 h.aω.1 ?_ ?_ (h.V1 G) ?_ ?_ ?_ ?_
 ·exact H.YQ h.aβ.1 (by rwa [←QA,←h.eq])
 ·exact H.YQ h.aα.1 (by rwa [←QA,←h5])
 ·rintro⟨g,hg⟩;rw[hg,←QA,h.eq]at h5;exact h.lαβ H ⟨g,R.YE h5 (h.symm.ne H)⟩
 ·intro h';have h6:=h.aδ.rd (h.δ0 H) hθ h';exact H.K7 h.aδ h.he (h6▸Z4 (h.er G) h.ee _) (h6▸PP h.ee _)
 ·rintro⟨g,hg⟩;have h6:β*δ=β*(g*ω):=by
   rw[←h.eq,h1,←QA,←hg,QA,←h.comm G];rfl
  have h7:=R.YH h6 (h.symm.ne H);by_cases hgN:R.N g
  ·exact h.aδ.2 g ω hgN h.aω.1 h7
  ·have h8:β*g≠0 :=QB (by rw[QA,←h6];exact h.symm.ne H:β*g*ω≠0)
   rw[R.mul_id hgN h8]at hg;exact h.aβ.2 _ _ hθ h.aα.1 hg.symm
 ·intro h';exact h.nb G _ (h.aβ.ld (h.β0 H) hθ h')
theorem alc {k:ℕ}(h1:α*γ=pw (α*ω) e (k+1)*α):False:=by
 have H:=G.base;have h2:pw (α*ω) e (k+2)*α≠0:=by
  have:=h.h0
  rwa [h1,←QA]at this
 have h3:=QB h2;have h4:pw (α*ω) e k*α*ω=pw (α*ω) e (k+1):=by
  rw[QA,←h.comm G];rfl
 have h5:α*γ=α*(ω*(pw (α*ω) e k*α)):=by
  rw[h1,←QA,←QA];rfl
 have h6:α*(ω*(pw (α*ω) e k*α)*ω)=pw (α*ω) e (k+2):=by
  rw[QA ω,h4,←QA];rfl
 have h7:ω*(pw (α*ω) e k*α)≠0:=QC (h5▸h.ne H);have h8:=QC h7;have hθ:R.N (pw (α*ω) e k*α):=J5 R h.aα.1 h8;refine G.ex.D5ii ω δ (pw (α*ω) e k*α) β ω h.aω.1 h.aω.1 ?_ ?_ (h.V1 G) ?_ ?_ ?_ (h.lθβ G k)
 ·refine H.YQ h.aβ.1 ?_;rw[←QA,←h.eq,h5,QA,h6];exact h3
 ·exact H.YQ h.aα.1 (h6▸h3)
 ·rintro⟨g,hg⟩;rw[hg,←QA,h.eq]at h5;exact h.lαβ H ⟨g,R.YE h5 (h.symm.ne H)⟩
 ·intro h';have h9:=h.aδ.rd (h.δ0 H) hθ h';rw[←h9,←QA,h.eq]at h5;exact h.lαβ H ⟨ω,R.YE h5 (h.symm.ne H)⟩
 ·rintro⟨g,hg⟩;rw[h4]at hg;rw[hg,h.eq,QA]at h1;have h9:=R.YH h1 (h.symm.ne H);by_cases hgN:R.N g
  ·exact h.aδ.2 g α hgN h.aα.1 h9
  ·have h10:β*g≠0:=by
    rw[←hg];exact QC (h3:α*ω*pw (α*ω) e (k+1)≠0)
   rw[R.mul_id hgN h10]at hg;exact h.nb G _ hg.symm
theorem stp {k:ℕ}{a κ:S}(ha:R.Q9 a)(haω:a≠ω)(hκ:R.N (a*κ))
  (h1:α*γ=pw (α*ω) e (k+1)*(α*(a*κ))):False:=by
 have H:=G.base;have h2:pw (α*ω) e (k+2)*(α*(a*κ))≠0:=by
  have:=h.h0
  rwa [h1,←QA]at this
 have h3:=QB h2;have h4:pw (α*ω) e k*α*ω=pw (α*ω) e (k+1):=by
  rw[QA,←h.comm G];rfl
 have h6:α*(ω*(pw (α*ω) e k*α)*ω)=pw (α*ω) e (k+2):=by
  rw[QA ω,h4,←QA];rfl
 have h7:α*(ω*(pw (α*ω) e k*α)*a)*κ=α*γ:=by
  rw[h1];change _=α*ω*pw (α*ω) e k*(α*(a*κ));simp only[QA]
 have h8:α*(ω*(pw (α*ω) e k*α)*a)≠0:=QB (h7▸h.ne H);have a0:a≠0:=QC (QC h8);have ω0:ω≠0:=QC (QB h.h0);refine G.ex.D5iv ω a (pw (α*ω) e k*α) β ω h.aω.1 ?_ ?_ (h.V1 G) ?_ ?_ ?_ ?_ (h.lθβ G k)
 ·exact H.YQ h.aα.1 (h6▸h3)
 ·exact H.YQ h.aα.1 h8
 ·exact fun h'=>haω (ha.ld a0 h.aω.1 h')
 ·exact fun h'=>haω (h.aω.ld ω0 ha.1 h').symm
 ·rintro⟨g,hg⟩;rw[h4]at hg;rw[hg,h.eq,QA]at h1;have h9:=R.YH h1 (h.symm.ne H);have h11:R.N (α*(a*κ)):=R.N_mul h.aα.1 hκ (QC h2);by_cases hgN:R.N g
  ·exact h.aδ.2 g _ hgN h11 h9
  ·have h10:β*g≠0:=by
    rw[←hg];exact QC (h3:α*ω*pw (α*ω) e (k+1)≠0)
   rw[R.mul_id hgN h10]at hg;exact h.nb G _ hg.symm
 ·rintro⟨g,hg⟩;refine nobeta H h.toCt h.aδ (h.rN G) (k:=g*κ) ?_;rw[←QA β,←hg,h1];change α*ω*pw (α*ω) e k*(α*(a*κ))=_;simp only[QA]
theorem main (d:S→ ℕ)(hd:∀a b,R.N a→ R.N b→ a*b≠0→ d a < d (a*b)∧d b < d (a*b)) :
  ∀(n k:ℕ) (κ:S),d κ=n→ R.N κ→ α*γ=pw (α*ω) e (k+1)*κ→ False:=by
 have H:=G.base;intro n
 induction n using Nat.strong_induction_on with
 | _ n ih =>
 intro k κ hn hκ h1;have h2:=h.ne H;rw[h1]at h2;have κ0:=QC h2;have h3:V (α*ω*κ):=by
  have h4:=h.v;rw[h1]at h4;change V (α*ω*pw (α*ω) e k*κ)at h4;rw[h.comm G,QA]at h4;exact H.V_r h4
 have pN:=h.pN G (QB h2);obtain⟨a,x,ha,rfl⟩:=H.last' hκ κ0;rw[←QA]at h3;have h4:=H.V_l h3;by_cases hβ:a=β
 ·subst hβ;exact nobeta H h.toCt h.aδ pN h1
 by_cases hα:a=α
 ·subst hα;by_cases hx:R.N x
  ·obtain⟨b,y,hb,rfl⟩:=H.last' hx (QC κ0);by_cases hω:b=ω
   ·subst hω;have h5:a*γ=pw (a*b) e (k+2)*y:=by
     rw[h1];change _=a*b*pw (a*b) e (k+1)*y;rw[h.comm G];simp only[QA]
    by_cases hy:R.N y
    ·refine ih (d y) ?_ (k+1) y rfl hy h5;have h6:=(hd (a*b) y (h.rN G) hy (by rwa [QA])).2
     rwa [QA,hn]at h6
    ·rw[R.mul_id hy (h5▸h.ne H)]at h5;exact h.idc G h5
   ·exact h.stp G hb hω hx h1
  ·rw[R.mul_id hx κ0]at h1;exact h.alc G h1
 ·have hrα:V (α*ω*α):=H.YL h.nγ (by rw[QA];exact h.h0)
  have hrβ:V (α*ω*β):=H.YL h.nδ (by rw[QA,←h.eq];exact h.h0)
  have a0:=QB κ0;exact G.ex.D31 α β a (α*ω) (h.rN G) hrα hrβ h4 (h.lαβ H) (h.lβα H)
   (fun h'=>hα (ha.ld a0 h.aα.1 h')) (fun h'=>hα (h.aα.ld (h.α0 H) ha.1 h').symm)
   (fun h'=>hβ (ha.ld a0 h.aβ.1 h')) (fun h'=>hβ (h.aβ.ld (h.β0 H) ha.1 h').symm)
end LS
theorem ldi (G:Good R V){α γ β δ ω:S}(h:Ct R V α γ β δ)(hr:R.YZ (α*ω))
  (h0:α*ω*(α*γ)≠0):¬LD β (α*ω)∧¬LD ω γ:=by
 have H:=G.base;have E:=G.ex;have L1:=Z3 G h h0;refine⟨L1,?_⟩;rintro⟨ξ,rfl⟩;have r0:=hr.2.1;have hω:R.N ω:=by
  by_contra hω;rw[R.mul_id hω r0]at hr;exact hr.LZ H h.aα
 have μr:α*(ω*ξ)=α*ω*ξ:=(QA _ _ _).symm;have h1:α*ω*α*(ω*ξ)≠0:=by rwa [QA]
 have h2:α*ω*β*δ≠0:=by rw[QA,←h.eq];exact h0
 have vα:V (α*ω*α):=H.YL h.nγ h1;have vβ:V (α*ω*β):=H.YL h.nδ h2;have v1:V (ω*α):=H.YQ h.aα.1 (by rw[←QA];exact H.V0 _ vα)
 have v2:V (ω*β):=H.YQ h.aα.1 (by rw[←QA];exact H.V0 _ vβ)
 by_cases hξ:R.N ξ
 ·have vrr:V (α*ω*(α*ω)):=H.YL hξ (by rwa [QA (α*ω),←μr])
  have aω:R.Q9 ω:=by
   refine⟨hω,fun x y hx hy e=>?_⟩;subst e;refine E.E7b β α x y y x α hx hy hy hx h.aα.1 ?_ ?_ ?_ (h.lαβ H)
   ·simpa only[QA]using vβ
   ·simpa only[QA]using vrr
   ·simpa only[QA]using L1
  have aδ:R.Q9 δ:=by
   refine⟨h.nδ,fun x y hx hy e=>?_⟩;subst e;refine E.E6 β x α ω ω α hx hω hω h.aα.1 ?_ ?_ L1 ?_
   ·exact H.YL hy (by simpa only[QA]using h2)
   ·simpa only[QA]using vrr
   ·rintro⟨g,hg⟩;have h3:α*(ω*ξ)=α*(g*y):=by rw[h.eq,←QA,hg,QA]
    have h4:=R.YH h3 (h.ne H);have h5:β*x≠0:=QB (by rw[QA];exact h.symm.ne H:β*x*y≠0)
    by_cases hgN:R.N g
    ·refine h.nl ?_;rw[h4];refine(R.JE h.aα.1 hgN hy).trans _ _ _ ?_;rw[←hg];exact(R.JE h.aβ.1 hx hy).symm
    ·rw[R.mul_id hgN (hg▸h5)]at hg;exact h.aα.2 β x h.aβ.1 hx hg.symm
  obtain⟨-,-,e,he,e1,e2,-⟩:=hr;have hee:e*e=e:=R.mul_id he (QB
   (by rw[QA,e1,e1];exact r0:e*e*(α*ω)≠0))
  have eα:e*α=α:=YX R he r0 e1;obtain⟨f,hf,f1,f2⟩:=h.cod H;have eβ:e*β=β:=by
   have h3:e*f*α≠0:=by rw[QA,f1,eα];exact h.α0 H
   have h4:e=f:=by rw[←R.mul_id hf (QB h3),R.id_mul he (QB h3)]
   rw[h4,f2]
  obtain⟨d,D,-,hd⟩:=H.len;have ls:LS R V α (ω*ξ) β δ ω e:=⟨h,aδ,aω,he,eα,eβ,e2,hee,h0⟩;refine ls.main G d hd _ 0 ξ rfl hξ ?_;change _=α*ω*e*ξ;rw[e2,μr]
 ·have hr':α*(ω*ξ)=α*ω:=by rw[μr,R.mul_id hξ (μr▸h.ne H)]
  have e3:β*δ=α*ω:=h.eq.symm.trans hr';refine E.D22 α β ω δ v1 v2 (H.YQ h.aβ.1 ?_) (H.YQ h.aβ.1 ?_) (h.lαβ H) (h.lβα H) ?_ ?_
  ·rw[←QA,e3];exact H.V0 _ vα
  ·rw[←QA,e3];exact H.V0 _ vβ
  ·rintro⟨g,rfl⟩;rw[←QA]at e3;exact h.lβα H ⟨g,(R.YE e3 (e3▸r0)).symm⟩
  ·rintro⟨g,rfl⟩;rw[←QA]at e3 r0;exact h.lαβ H ⟨g,R.YE e3 (e3▸r0)⟩
theorem CtL.out (G:Good R V){α γ β δ r:S}(h:CtL R V α γ β δ r) :
  ∃ω,r=α*ω∧¬LD β r∧¬LD ω γ:=by
 obtain⟨ω,rfl⟩:=h.ld;exact⟨ω,rfl,ldi G h.toCt h.gen h.ne'⟩
end D1
end Ray
namespace Ray
section D2
variable {S:Type} [SemigroupWithZero S]{R:Ray S}{V:S→ Prop}
def Opp (R:Ray S)(z μ:S):Prop :=∃e f,¬R.N e∧¬R.N f∧e*μ=μ∧z*e=z∧μ*f=μ∧f*z=z
structure JG (R:Ray S)(α γ β δ ω η:S):Prop where
 aα:R.Q9 α
 aβ:R.Q9 β
 aδ:R.Q9 δ
 nγ:R.N γ
 nω:R.N ω
 nη:R.N η
 eq:α*γ=β*δ
 sq:ω*α=γ*η
 ne:α*ω*α*γ≠0
 r1:∀e u,¬R.N e→ e*α=α→ u≠0→ R.N u→ e*u=u→ u*e=u→ u=α*ω
 t1:∀e u,¬R.N e→ γ*e=γ→ u≠0→ R.N u→ e*u=u→ u*e=u→ u=η*γ
 ωγ:¬LD γ ω
 γω:¬LD ω γ
 βr:¬LD β (α*ω)
 δt:¬RD δ (η*γ)
 uniq:∀g d,α*g=β*d→ α*g≠0→ ∃k,g=γ*k∧d=δ*k
theorem YZ.only {r e u:S}(hr:R.YZ r)(rr:r*r=0)(he:¬R.N e)(h1:e*r=r)(h1':r*e=r)
  (h0:u≠0)(hN:R.N u)(h2:e*u=u)(h3:u*e=u):u=r:=by
 rcases hr.dvd he h1 h0 hN h2 h3 with h4|⟨⟨k,hk⟩,-⟩
 ·exact h4
 have hk0:r*k≠0:=hk▸h0;by_cases nk:R.N k
 ·exfalso;have k1:e*k=k:=YR R he hk0 h1';have k2:k*e=k:=Y6 R he hk0 (hk▸h3);rcases hr.dvd he h1 (QC hk0) nk k1 k2 with rfl|⟨⟨k',rfl⟩,-⟩
  ·exact hk0 rr
  ·exact hk0 (by rw[←QA,rr,zero_mul])
 ·rw[hk,R.mul_id nk hk0]
structure Ctr (R:Ray S)(V:S→ Prop)(α γ β δ ω:S):Prop where
 aα:R.Q9 α
 aβ:R.Q9 β
 nγ:R.N γ
 nδ:R.N δ
 nω:R.N ω
 eq:α*γ=β*δ
 v:V (α*γ)
 nl:¬R.YD (α,γ) (β,δ)
 ne:α*ω*α*γ≠0
 gen:R.YZ (α*ω)
 ωγ:¬LD ω γ
 βr:¬LD β (α*ω)
namespace Ctr
variable {α γ β δ ω:S}(hG:Good R V)(h:Ctr R V α γ β δ ω)
include hG h
theorem e0:α*γ≠0:=hG.base.V0 _ h.v
theorem e0':β*δ≠0:=h.eq▸h.e0 hG
theorem ab:α≠β:=by
 rintro rfl;exact h.nl (R.YH h.eq (h.e0 hG)▸Relation.EqvGen.refl _)
theorem nab:¬LD α β:=fun h1=>h.ab hG (h.aβ.ld (QB (h.e0' hG)) h.aα.1 h1).symm
theorem nba:¬LD β α:=fun h1=>h.ab hG (h.aα.ld (QB (h.e0 hG)) h.aβ.1 h1)
theorem ngd:¬RD γ δ:=by
 rintro⟨x,hx⟩;refine h.nba hG ⟨x,R.YE (c:=γ) ?_ (h.e0 hG)⟩;rw[QA,←hx,h.eq]
theorem ndg:¬RD δ γ:=by
 rintro⟨x,hx⟩;refine h.nab hG ⟨x,R.YE (c:=δ) ?_ (h.e0' hG)⟩;rw[QA,←hx,h.eq]
theorem ne1:ω*(α*γ)≠0:=fun h1=>h.ne (by rw[QA,QA,h1,mul_zero])
theorem ne2:α*(ω*(β*δ))≠0:=by
 have:=h.ne
 rwa [QA,QA,h.eq]at this
theorem TX:ω*α≠0:=by
 have:=h.ne1 hG
 rw[←QA]at this;exact QB this
theorem XK:ω*β≠0:=by
 have:=h.ne1 hG
 rw[h.eq,←QA]at this;exact QB this
theorem KE:α*(ω*α)≠0:=by
 have:=QB h.ne
 rwa [QA]at this
theorem WB:α*(ω*β)≠0:=by
 have:=h.ne2 hG
 rw[←QA ω,←QA α]at this;exact QB this
theorem N0:V (α*ω*α):=hG.base.YL h.nγ h.ne
theorem WQ:V (α*ω*β):=by
 refine hG.base.YL h.nδ ?_
 have:=h.ne2 hG
 rwa [←QA ω,←QA α,←QA α]at this
theorem tri:LD γ (ω*α)∨LD γ (ω*β):=by
 by_contra hc;rw[not_or]at hc;exact hG.ex.D5iv α β ω γ α h.aα.1 (h.N0 hG) (h.WQ hG) h.v (h.nab hG) (h.nba hG) hc.1 hc.2 h.ωγ
theorem ldii (h1:¬LD γ (ω*α)):¬LD γ (ω*β):=by
 rintro⟨η,hη⟩;have B:=hG.base;have hγη:γ*η≠0:=hη▸h.XK hG;have nη:R.N η:=by
  by_contra hn;rw[R.mul_id hn hγη]at hη;exact h.ωγ ⟨β,hη.symm⟩
 have hrβ:α*(ω*β)=β*(δ*η):=by rw[hη,←QA,h.eq,QA]
 have hrμ:α*(ω*(β*δ))=β*(δ*η*δ):=by rw[←QA ω,←QA α,hrβ,QA]
 have n1:β*(δ*η*δ)≠0:=hrμ▸h.ne2 hG;have n2:δ*η*δ≠0:=QC n1;have hδ0:δ≠0:=QC n2;have hδη:δ*η≠0:=QB n2;have hβη:¬RD β (δ*η):=by
  rintro⟨x,hx⟩;refine h.βr ⟨x,R.YE (c:=β) ?_ ?_⟩
  ·rw[QA,hrβ,hx,QA]
  ·rw[QA];exact h.WB hG
 have nδη:R.N (δ*η):=R.N_mul h.nδ nη hδη;have hθ1:¬RD γ (δ*η*δ):=by
  rintro⟨θ,hθ⟩;have hθ0:θ*γ≠0:=hθ▸n2;have a1:¬RD α θ:=by
   rintro⟨x,rfl⟩;refine hβη ⟨x,R.YE (c:=δ) ?_ n2⟩;rw[hθ,QA,h.eq,QA]
  have a2:¬LD θ (δ*η):=by
   rintro⟨x,hx⟩;refine h.ndg hG ⟨x,?_⟩;refine(R.YH (a:=θ) ?_ ?_).symm
   ·rw[←QA,←hx,hθ]
   ·rwa [←QA,←hx]
  have a3:¬LD (δ*η) θ:=by
   rintro⟨x,rfl⟩;refine h.nba hG ⟨x,R.YE (c:=γ) ?_ (h.e0 hG)⟩;rw[h.eq,QA];congr 1;refine R.YH (a:=δ*η) ?_ n2;rw[hθ,QA]
  have a4:¬RD θ α:=by
   rintro⟨x,hx⟩;by_cases hθN:R.N θ
   ·exact a1 ((h.aα.rd (QB (h.e0 hG)) hθN ⟨x,hx⟩) ▸
     RD.rfl' R (QB (h.e0 hG)))
   ·have h2:θ*γ=γ:=R.id_mul hθN hθ0;have h3:α*θ=α:=by
     obtain⟨e,he,h4,h5⟩:=mid R (h.e0 hG)
     have:θ=e:=by
      have h6:θ*e=e:=by
       refine R.id_mul hθN ?_;intro h7;apply hθ0;rw[←h5,←QA,h7,zero_mul]
      have h7:θ*e=θ:=by
       refine R.mul_id he ?_;rw[h6];rintro rfl;exact hθ0 (by rw[←h5];simp)
      exact h7.symm.trans h6
     rw[this,h4]
    have h4:β=α*(δ*η):=by
     refine R.YE (c:=δ) ?_ (h.e0' hG);rw[←h.eq,QA,hθ,h2]
    exact h.aβ.2 α (δ*η) h.aα.1 nδη h4
  refine hG.ex.C4 β α θ (δ*η) (B.V_l (h.eq▸h.v)) (B.V_l h.v) (B.YL h.nγ hθ0)
   (B.YL h.nδ n2) ?_ ?_ ?_ ?_ (h.nba hG) (h.nab hG) a1 a4 a2 a3 ?_ hβη
  ·exact KW h.eq.symm (h.e0' hG)
  ·exact L3 (h.e0 hG) hθ0
  ·exact KW hθ.symm hθ0
  ·exact L3 n2 (h.e0' hG)
  ·exact fun h2=>h.aβ.2 δ η h.nδ nη (h.aβ.rd (QB (h.e0' hG)) nδη h2)
 have hθ2:¬LD β (α*(ω*α)):=by
  rintro⟨θ,hθ⟩;have hθ0:β*θ≠0:=hθ▸h.KE hG;have hne:α*(ω*(α*γ))≠0:=by have:=h.ne;rwa [QA,QA]at this
  have hθγ:θ*γ≠0:=by
   intro h2;apply hne;rw[←QA ω,←QA α,hθ,QA,h2,mul_zero]
  have a1:¬LD δ θ:=by
   rintro⟨x,rfl⟩;refine h1 ⟨x,R.YH (a:=α) ?_ (h.KE hG)⟩;rw[hθ,←QA,←h.eq,QA]
  have a2:¬LD θ δ:=by
   rintro⟨x,rfl⟩;refine h.ωγ ⟨α*x,R.YH (a:=α) ?_ (h.e0 hG)⟩;rw[h.eq,←QA,←hθ];simp only[QA]
  have a3:¬RD θ (ω*α):=by
   rintro⟨x,hx⟩;refine h.nab hG ⟨x,R.YE (c:=θ) ?_ hθ0⟩;rw[←hθ,hx,QA]
  have a4:¬RD (ω*α) θ:=by
   rintro⟨x,rfl⟩;refine h.nba hG ⟨x,R.YE (c:=ω*α) ?_ (h.KE hG)⟩;rw[hθ,QA]
  have hωα:=h.ne1 hG;rw[←QA]at hωα;refine hG.ex.C4 δ θ (ω*α) γ (B.V_r (h.eq▸h.v)) (B.YL h.nγ hθγ) (B.YL h.nγ hωα)
   (B.V_r h.v) ?_ ?_ ?_ ?_ a1 a2 a3 a4 (fun h2=>h.ωγ h2.N7) h1 (h.ngd hG) (h.ndg hG)
  ·obtain⟨e,he,h2,h3⟩:=mid R (h.e0' hG);exact⟨e,he,h3,YR R he hθ0 h2⟩
  ·exact L3 hθγ hωα
  ·obtain⟨e,he,h2,h3⟩:=mid R hγη;obtain⟨f,hf,h4,h5⟩:=mid R (h.e0 hG);refine⟨f,hf,?_,h5⟩;rw[←QA]
   have:α*ω≠0:=QB (b:=α) (by rw[QA];exact h.KE hG)
   rw[YR R hf this h4]
  ·exact J8 h.eq (h.e0 hG)
 refine hG.ex.Sq δ γ β α η δ ω α h.nδ h.aα.1 h.eq.symm (h.eq▸h.v) ?_ ?_ (h.ndg hG) hθ1 hβη ?_ ?_ (h.nab hG) ?_ h.ωγ
 ·exact B.YQ h.aβ.1 n1
 ·exact h.N0 hG
 ·rintro⟨x,hx⟩;refine h.ωγ ⟨x,R.YE (c:=η) ?_ hγη⟩;rw[←hη,hx,QA]
 ·rwa [QA]
 ·exact h1
section Diamond
variable {η:S}(hη:ω*α=γ*η)
include hη
theorem KL:γ*η≠0:=hη▸h.TX hG
theorem UI:R.N η:=by
 by_contra hn;rw[R.mul_id hn (h.KL hG hη)]at hη;exact h.ωγ ⟨α,hη.symm⟩
theorem PK:α*(ω*α)=β*(δ*η):=by rw[hη,←QA,h.eq,QA]
theorem PL:α*ω*(α*γ)=α*γ*(η*γ):=by
 rw[QA,←QA ω,hη];simp only[QA]
theorem NE:α*γ*(η*γ)≠0:=by
 rw[←h.PL hG hη,←QA];exact h.ne
theorem d_t:η*γ≠0:=QC (h.NE hG hη)
theorem NF:¬LD γ ω:=by
 rintro⟨x,hx⟩;exact h.βr ⟨δ*x,by rw[hx,←QA,h.eq,QA]⟩
theorem TJ:¬RD α η:=by
 rintro⟨x,hx⟩;refine h.NF hG hη ⟨x,R.YE (c:=α) ?_ (h.TX hG)⟩;rw[hη,hx,QA]
theorem N3:¬RD η α:=by
 rintro⟨x,hx⟩;refine h.ωγ ⟨x,R.YE (c:=η) ?_ (h.KL hG hη)⟩;rw[←hη,hx,QA]
theorem UJ:R.Q9 δ:=by
 refine⟨h.nδ,fun δ₁ δ₂ n1 n2 hδ=>?_⟩;have B:=hG.base;have e1:α*γ=β*δ₁*δ₂:=by rw[h.eq,hδ,QA]
 have h12:β*δ₁≠0:=QB (e1▸h.e0 hG);have nβδ:R.N (β*δ₁):=R.N_mul h.aβ.1 n1 h12;have hξ:¬RD δ₂ γ:=by
  rintro⟨x,hx⟩;have h3:α*x=β*δ₁:=by
   refine R.YE (c:=δ₂) ?_ ?_
   ·rw[QA,←hx,e1]
   ·rw[QA,←hx];exact h.e0 hG
  by_cases hxN:R.N x
  ·refine h.nl ?_;rw[hx,hδ];refine(R.JE h.aα.1 hxN n2).trans _ _ _ ?_;rw[h3];exact(R.JE h.aβ.1 n1 n2).symm
  ·rw[R.mul_id hxN (h3▸h12)]at h3;exact h.aα.2 _ _ h.aβ.1 n1 h3
 have h4:ω*(β*δ₁)≠0:=by
  have:=h.ne1 hG
  rw[e1,←QA]at this;exact QB this
 have v4:V (ω*(β*δ₁)):=by
  refine B.YL n2 ?_
  have:=h.ne1 hG
  rwa [e1,←QA]at this
 have a1:¬LD α (β*δ₁):=by
  rintro⟨x,hx⟩;refine hξ ⟨x,R.YH (a:=α) ?_ (h.e0 hG)⟩;rw[e1,hx,QA]
 have hηδ:β*(δ*η)≠0:=h.PK hG hη▸h.KE hG;have hθ:¬LD γ (ω*(β*δ₁)):=by
  rintro⟨θ,hθ⟩;have hγθ:γ*θ≠0:=hθ▸h4;have h5:ω*(β*δ₁)*δ₂≠0:=by
   have:=h.ne1 hG
   rwa [e1,←QA]at this
  refine hG.ex.C4 α (β*δ₁) θ η (B.V_l h.v) (B.V_r v4) (B.V_r (hθ▸v4))
   (B.YQ h.nγ (h.KL hG hη)) (KW e1 (h.e0 hG)) (J8 hθ h4) ?_ (J8 hη.symm (h.KL hG hη)) a1 ?_ ?_ ?_ ?_ ?_
   (h.N3 hG hη) (h.TJ hG hη)
  ·obtain⟨e,he,h6,h7⟩:=mid R hγθ;exact⟨e,he,h7,YR R he (h.KL hG hη) h6⟩
  ·exact fun h6=>h.nba hG h6.N7
  ·rintro⟨x,hx⟩;refine h.NF hG hη ⟨x,R.YE (c:=β*δ₁) ?_ h4⟩;rw[hθ,hx,QA]
  ·rintro⟨x,hx⟩;refine h.ωγ ⟨x,R.YE (c:=θ) ?_ hγθ⟩;rw[←hθ,hx,QA]
  ·rintro⟨x,hx⟩;refine a1 ?_ |>.elim;have h6:β*δ₁*x=α:=by
    refine R.YH (a:=ω) ?_ ?_
    ·rw[←QA,hθ,QA,←hx,hη]
    ·rw[←QA,hθ,QA,←hx];exact h.KL hG hη
   exact absurd ⟨δ₁*x,by rw[←h6,QA]⟩ (h.nba hG)
  ·rintro⟨x,hx⟩;refine a1 ⟨x,R.YH (a:=ω) ?_ h4⟩;rw[hθ,hx,←QA,←hη,QA]
 refine hG.ex.Sq η α γ ω δ₂ δ₁ β δ₁ n1 n1 hη.symm ?_ ?_ ?_ (h.N3 hG hη) ?_ ?_ hξ ?_ h.ωγ a1 (h.nba hG)
 ·rw[←hη];refine B.YQ h.aα.1 (h.KE hG)
 ·rw[←hδ];exact B.YQ h.aβ.1 hηδ
 ·rwa [QA]
 ·rw[←hδ];rintro⟨x,hx⟩;refine h.βr ⟨x,R.YE (c:=α) ?_ ?_⟩
  ·rw[QA,h.PK hG hη,hx,QA]
  ·rw[QA];exact h.KE hG
 ·rw[←hδ];exact h.ngd hG
 ·rwa [QA]
theorem XL:¬RD δ (η*γ):=by
 rintro⟨ξ,hξ⟩;have B:=hG.base;have hμt:=h.NE hG hη;have h1:γ*ξ*δ≠0:=by
  rw[QA,←hξ];rw[QA]at hμt;exact QC hμt
 have h2:δ*ξ*δ≠0:=by
  rw[QA,←hξ];rw[h.eq,QA]at hμt;exact QC hμt
 have hηδ:β*(δ*η)≠0:=h.PK hG hη▸h.KE hG;refine hG.ex.D22 η ξ γ δ ?_ (B.YL h.nδ h1) (B.YQ h.aβ.1 hηδ) (B.YL h.nδ h2) ?_ ?_ (h.ngd hG) (h.ndg hG)
 ·rw[←hη];exact B.YQ h.aα.1 (h.KE hG)
 ·rintro⟨x,hx⟩;refine h.ndg hG ⟨x,R.YH (a:=η) ?_ (h.d_t hG hη)⟩;rw[hξ,hx,QA]
 ·rintro⟨x,hx⟩;refine h.ngd hG ⟨x,(R.YH (a:=ξ) ?_ ?_).symm⟩
  ·rw[←hξ,hx,QA]
  ·rw[←QA,←hx];exact h.d_t hG hη
theorem XM (g d:S)(h1:α*g=β*d)(h0:α*g≠0):∃k,g=γ*k∧d=δ*k:=by
 have B:=hG.base;have h0':β*d≠0:=h1▸h0;have hg0:=QC h0;have hd0:=QC h0';have aδ:=h.UJ hG hη;by_cases c1:LD γ g
 ·obtain⟨k,rfl⟩:=c1;refine⟨k,rfl,R.YH (a:=β) ?_ h0'⟩;rw[←h1,←QA,h.eq,QA]
 by_cases c2:LD δ d
 ·obtain⟨k,rfl⟩:=c2;refine⟨k,R.YH (a:=α) ?_ h0,rfl⟩;rw[h1,←QA,←h.eq,QA]
 have nd:R.N d:=by
  by_contra hd;rw[R.mul_id hd h0']at h1;by_cases hg:R.N g
  ·exact h.aβ.2 _ _ h.aα.1 hg h1.symm
  ·exact h.ab hG (R.mul_id hg h0▸h1)
 have ng:R.N g:=by
  by_contra hg;rw[R.mul_id hg h0]at h1;exact h.aα.2 _ _ h.aβ.1 nd h1
 have c3:¬LD d δ:=fun h2=>c2 (by rw[aδ.ld (QC (h.e0' hG)) nd h2];exact LD.rfl' R hd0)
 have c4:¬LD g γ:=by
  rintro⟨k,hk⟩;refine c3 ⟨k,R.YH (a:=β) ?_ (h.e0' hG)⟩;rw[←h.eq,hk,←QA,h1,QA]
 refine(hG.ex.C4 γ g d δ (B.V_r h.v) (B.YQ h.aα.1 h0) (B.YQ h.aβ.1 h0') (B.V_r (h.eq▸h.v))
  ?_ (J8 h1 h0) ?_ (J8 h.eq.symm (h.e0' hG)) c1 c4 ?_ ?_ c3 c2 (h.ndg hG) (h.ngd hG)).elim
 ·obtain⟨e,he,h6,h7⟩:=mid R (h.e0 hG);exact⟨e,he,h7,YR R he h0 h6⟩
 ·obtain⟨e,he,h6,h7⟩:=mid R (h.e0' hG);exact⟨e,he,YR R he h0' h6,h7⟩
 ·rintro⟨x,hx⟩;refine h.nba hG ⟨x,R.YE (c:=g) ?_ h0⟩;rw[h1,hx,QA]
 ·rintro⟨x,hx⟩;refine h.nab hG ⟨x,R.YE (c:=d) ?_ h0'⟩;rw[←h1,hx,QA]
theorem Z5:¬V (η*ω):=fun h1 =>
 hG.ex.D22 γ ω α η h.v (hG.base.V_l (h.N0 hG))
  (hG.base.YQ (R.N_mul h.aα.1 h.nγ (h.e0 hG)) (h.NE hG hη)) h1
  (h.NF hG hη) h.ωγ (h.TJ hG hη) (h.N3 hG hη)
theorem TK (a:S)(ha:R.N a):a*(η*ω)=0∧η*ω*a=0:=by
 by_cases h0:η*ω=0
 ·rw[h0,mul_zero,zero_mul];exact⟨rfl,rfl⟩
 ·exact(hG.base.Vs _ a h0 (h.Z5 hG hη) ha).symm
theorem UW:α*ω*(α*ω)=0:=by
 rw[QA,←QA ω,hη,QA,(h.TK hG hη γ h.nγ).1,mul_zero]
theorem UX:η*γ*(η*γ)=0:=by
 rw[QA,←QA γ,←hη,←QA,←QA,(h.TK hG hη α h.aα.1).2,zero_mul]
theorem UY (e u:S)(he:¬R.N e)(h1:e*α=α)(h0:u≠0)(hN:R.N u)(h2:e*u=u)(h3:u*e=u) :
  u=α*ω:=by
 have hμ:α*ω*(α*γ)≠0:=by have:=h.ne;rwa [QA]at this
 exact h.gen.only (h.UW hG hη) he (by rw[←QA,h1])
  (YV R he hμ (by rw[←QA,h1])) h0 hN h2 h3
theorem Z6 (gt:R.YZ (η*γ))(e u:S)(he:¬R.N e)(h1:γ*e=γ)(h0:u≠0)(hN:R.N u)
  (h2:e*u=u)(h3:u*e=u):u=η*γ :=gt.only (h.UX hG hη) he (by rw[←QA,YR R he (h.KL hG hη) h1]) (by rw[QA,h1])
  h0 hN h2 h3
theorem d_w (gt:R.YZ (η*γ)):R.JG α γ β δ ω η where
 aα:=h.aα
 aβ:=h.aβ
 aδ:=h.UJ hG hη
 nγ:=h.nγ
 nω:=h.nω
 nη:=h.UI hG hη
 eq:=h.eq
 sq:=hη
 ne:=h.ne
 r1:=h.UY hG hη
 t1:=h.Z6 hG hη gt
 ωγ:=h.NF hG hη
 γω:=h.ωγ
 βr:=h.βr
 δt:=h.XL hG hη
 uniq:=h.XM hG hη
end Diamond
theorem sq:∃η,ω*α=γ*η:=by
 by_cases h1:LD γ (ω*α)
 ·exact h1
 ·exact((h.tri hG).elim h1 (h.ldii hG h1)).elim
end Ctr
end D2
end Ray
namespace Ray
section D2q
variable {S:Type} [SemigroupWithZero S]{R:Ray S}{V:S→ Prop}
def KF (R:Ray S)(μ:S):Prop :=∃e s,¬R.N e∧R.N s∧e*s=s∧s*e=s∧(s*μ≠0∨μ*s≠0)
def HZ (R:Ray S)(V:S→ Prop)(μ:S):Prop :=∀z,z≠0→ ¬V z→ ¬R.Opp z μ∧(R.Cdm μ z→ R.Dmn μ z)
def KM (R:Ray S)(V:S→ Prop):Prop:=∀α γ β δ,R.Q9 α→ R.Q9 β→ R.N γ→ R.N δ → α*γ=β*δ→ V (α*γ)→ ¬R.YD (α,γ) (β,δ)→ KF R (α*γ) → ∃ω η,JG R α γ β δ ω η∨JG R β δ α γ ω η
def NA (R:Ray S)(V:S→ Prop):Prop:=∀α γ β δ,R.Q9 α→ R.Q9 β→ R.N γ→ R.N δ → α*γ=β*δ→ V (α*γ)→ ¬R.YD (α,γ) (β,δ)→ KF R (α*γ)→ HZ R V (α*γ) → ∃ω η,Dia R α γ β δ ω η∨Dia R β δ α γ ω η
def KI (R:Ray S)(V:S→ Prop):Prop:=∀α γ β δ ω,CtL R V α γ β δ (α*ω)→ R.N ω → ¬LD ω γ∧¬LD β (α*ω)
theorem CtL.ctr (H:YI R V)(L:KI R V){α γ β δ r:S}(h:CtL R V α γ β δ r) :
  ∃ω,r=α*ω∧Ctr R V α γ β δ ω:=by
 obtain⟨ω,rfl⟩:=h.ld;have nω:R.N ω:=by
  by_contra hn
  have:=h.gen
  rw[R.mul_id hn h.gen.2.1]at this;exact this.LZ H h.aα
 obtain⟨h1,h2⟩:=L _ _ _ _ _ h nω;refine⟨ω,rfl,h.aα,h.aβ,h.nγ,h.nδ,nω,h.eq,h.v,h.nl,?_,h.gen,h1,h2⟩;rw[QA];exact h.ne'
theorem CtL.sq (G:Good R V)(L:KI R V){α γ β δ r:S}(h:CtL R V α γ β δ r) :
  ∃ω η,r=α*ω∧Ctr R V α γ β δ ω∧ω*α=γ*η∧r*r=0∧η*γ*(η*γ)=0 ∧r*(α*γ)=α*γ*(η*γ):=by
 obtain⟨ω,rfl,c⟩:=h.ctr G.base L;obtain⟨η,hη⟩:=c.sq G;exact⟨ω,η,rfl,c,hη,c.UW G hη,c.UX G hη,c.PL G hη⟩
theorem CtL.Z7 (G:Good R V)(L':KI R.op (fun a:Sᵐᵒᵖ=>V a.unop)){α γ β δ ω η:S}
  (h:Ctr R V α γ β δ ω)(hη:ω*α=γ*η):R.YZ (η*γ):=by
 have H:=G.base;have hc:Ct R V α γ β δ:=⟨h.aα,h.aβ,h.nγ,h.nδ,h.eq,h.v,h.nl⟩;have h0:=h.e0 G;have hμt:=h.NE G hη;have t0:=h.d_t G hη;have nt:R.N (η*γ):=R.N_mul (h.UI G hη) h.nγ t0;have nμ:R.N (α*γ):=R.N_mul h.aα.1 h.nγ h0;obtain⟨f,hf,f1,f2⟩:=mid R (h.KL G hη);have tf:η*γ*f=η*γ:=by rw[QA,f1]
 have ft:f*(η*γ)=η*γ:=by rw[←QA,f2]
 have μf:α*γ*f=α*γ:=by rw[QA,f1]
 obtain⟨g,hg,g1,g2,g3⟩:=H.KR t0 nt hf ft tf;have m0:α*γ*g≠0:=by
  rcases g3 with g3|⟨⟨k,hk⟩,-⟩
  ·rwa [←g3]
  ·rw[hk,←QA]at hμt;exact QB hμt
 have key:g*g=0→ R.YZ (η*γ):=fun gg=>by rw[hg.only gg hf g1 g2 t0 nt ft tf];exact hg
 obtain⟨q,s,q',s',hc',q1,q2,d1,d2,-,-⟩:=hc.firsts H;have sf:s*f=s:=Y6 R hf (q1▸h0) (by rw[q1,μf])
 have sf':s'*f=s':=Y6 R hf (q2▸h0) (by rw[q2,μf])
 have g':R.op.YZ (QX g):=L5.2 hg;have c1:R.op.Cdm (QX g) (QX s):=Y5.2 ⟨f,hf,g2,sf⟩;have c2:R.op.Cdm (QX g) (QX s'):=Y5.2 ⟨f,hf,g2,sf'⟩;have n1:QX g*(QX s*QX q)≠0:=fun h3=>m0 (by
  have:q*s*g=0:=congrArg QY h3
  rw[←q1,this])
 have n2:QX g*(QX s'*QX q')≠0:=fun h3=>m0 (by
  have:q'*s'*g=0:=congrArg QY h3
  rw[←q2,this])
 have fin:∀ζ,α*γ*g=ζ*(α*γ)→ R.YZ (η*γ):=by
  intro ζ hζ;obtain⟨e,he,e1⟩:=R.Y9 h0;have s0:ζ*(α*γ)≠0:=hζ▸m0;have ns:R.N ζ:=by
   by_contra ns;rw[R.id_mul ns s0]at hζ;exact H.PJ hζ.symm h0 nμ hg.1
  have:=h.UY G hη e ζ he (YX R he h0 e1) (QB s0) ns
   (YX R he s0 (by rw[←hζ,←QA,e1])) (YV R he s0 e1)
  rw[this,h.PL G hη]at hζ;rw[←R.YH hζ m0];exact hg
 rcases F1 G.op hc' g' c1 n1 with h3|h3|⟨ξ,h3⟩|⟨ξ,h3⟩
 ·obtain⟨-,-,-,-,-,h4,-⟩:=CtL.sq G.op L' ⟨hc',g',c1,n1,h3⟩;exact key (congrArg QY h4)
 ·obtain⟨-,-,-,-,-,h4,-⟩:=CtL.sq G.op L' ⟨hc'.symm,g',c2,n2,h3⟩;exact key (congrArg QY h4)
 ·have:q*s*g=q*ξ.unop*(q*s):=congrArg QY h3
  exact fin _ (by rw[←q1,this])
 ·have:q*s*g=q'*ξ.unop*(q*s):=congrArg QY h3
  exact fin _ (by rw[←q1,this])
theorem CtL.w (G:Good R V)(L:KI R V)(L':KI R.op (fun a:Sᵐᵒᵖ=>V a.unop)){α γ β δ r:S}
  (h:CtL R V α γ β δ r):∃ω η,JG R α γ β δ ω η:=by
 obtain⟨ω,η,-,c,hη,-⟩:=h.sq G L;exact⟨ω,η,c.d_w G hη (CtL.Z7 G L' c hη)⟩
theorem CtL.back (G:Good R V)(L':KI R.op (fun a:Sᵐᵒᵖ=>V a.unop)){α γ β δ q s q' s' t:S}
  (hc:Ct R V α γ β δ)(q1:q*s=α*γ)(d1:RD s γ)
  (h:CtL R.op (fun a:Sᵐᵒᵖ=>V a.unop) (QX s) (QX q) (QX s') (QX q') (QX t)) :
  (∃r,CtL R V α γ β δ r)∨∃r,CtL R V β δ α γ r:=by
 have H:=G.base;have h0:=hc.ne H;have nμ:R.N (α*γ):=R.N_mul hc.aα.1 hc.nγ h0;obtain⟨ω',η',-,c,hη,tt,-,hμ⟩:=h.sq G.op L';have gt:R.YZ t:=L5.1 h.gen;have h1:q*s*t=q*η'.unop*(q*s):=congrArg QY hμ;have h2:q*s*t≠0:=fun h3=>h.ne' (QE h3);have tt':t*t=0:=MulOpposite.op_injective tt;obtain⟨x,hx⟩:=d1;have h2':α*γ*t≠0:=by rwa [←q1]
 have hq:q=α*x:=by
  refine R.YE (c:=s) ?_ (q1▸h0);rw[q1,hx,QA]
 have h3:q*η'.unop*(α*γ)=α*γ*t:=by rw[←q1,h1]
 have r0:q*η'.unop*(α*γ)≠0:=h3▸h2';obtain⟨e,he,e1⟩:=R.Y9 h0;have eα:=YX R he h0 e1;obtain⟨f,hf,f1⟩:=R.Y3 h0;have ft:f*t=t:=YR R hf h2' f1;have tf:t*f=t:=by
  obtain⟨f',hf',f2,f3⟩:=Y5.1 h.cd;have h4:f*f'≠0:=by
   intro h5;apply h0
   have:α*γ*f'=α*γ:=by rw[←q1,QA];congr 1
   rw[←this,←f1,QA,h5,mul_zero]
  have:f=f':=(R.mul_id hf' h4).symm.trans (R.id_mul hf h4)
  rw[this];exact f2
 have nr:R.N (q*η'.unop):=JB R h.nγ (QB r0);have re:q*η'.unop*e=q*η'.unop:=YV R he r0 e1;have er:e*(q*η'.unop)=q*η'.unop:=YX R he r0 (by rw[h3,←QA,e1])
 obtain⟨g,hg,g1,g2,g3⟩:=H.KR (QB r0) nr he er re;have m0:g*(α*γ)≠0:=by
  rcases g3 with g3|⟨-,⟨k,hk⟩⟩
  ·rwa [←g3]
  ·rw[hk,QA]at r0;exact QC r0
 have cg:R.Cdm g α:=⟨e,he,g1,eα⟩;have cg':R.Cdm g β:=⟨e,he,g1,YX R he (hc.eq▸h0) (by rw[←hc.eq,e1])⟩
 have fin:∀ζ,g*(α*γ)=α*γ*ζ→ LD α g:=by
  intro ζ hζ;have z0:α*γ*ζ≠0:=hζ▸m0;have nz:R.N ζ:=by
   by_contra nz;rw[R.mul_id nz z0]at hζ;exact H.PI hζ.symm h0 nμ hg.1
  have h5:ζ=t:=gt.only tt' hf ft tf (QC z0) nz (YR R hf z0 f1)
   (Y6 R hf z0 (by rw[←hζ,QA,f1]))
  rw[h5,←h3]at hζ;rw[R.YE hζ m0,hq,QA];exact LD.self _ _
 rcases F1 G hc hg cg m0 with h4|h4|⟨ξ,h4⟩|⟨ξ,h4⟩
 ·exact Or.inl ⟨g,hc,hg,cg,m0,h4⟩
 ·exact Or.inr ⟨g,hc.symm,hg,cg',hc.eq▸m0,h4⟩
 ·exact Or.inl ⟨g,hc,hg,cg,m0,fin _ h4⟩
 ·exact Or.inl ⟨g,hc,hg,cg,m0,fin _ h4⟩
theorem KF.nd {α γ:S}(h:KF R (α*γ)):ND R (α*γ):=by
 obtain⟨e,s,he,hs,h1,h2,h3|h3⟩:=h
 ·obtain⟨f,hf,h4,h5⟩:=mid R h3;exact⟨s,hs,Or.inl ⟨⟨e,he,h1,YR R he h3 h2⟩,h3⟩⟩
 ·exact⟨s,hs,Or.inr ⟨⟨e,he,h2,YV R he h3 h1⟩,h3⟩⟩
theorem LA (G:Good R V)(L:KI R V)(L':KI R.op (fun a:Sᵐᵒᵖ=>V a.unop)):KM R V:=by
 intro α γ β δ aα aβ nγ nδ eq v nl nd;have hc:Ct R V α γ β δ:=⟨aα,aβ,nγ,nδ,eq,v,nl⟩;have key:(∃r,CtL R V α γ β δ r)∨∃r,CtL R V β δ α γ r:=by
  rcases Z2 G hc nd.nd with h|h|⟨q,s,q',s',t,q1,q2,d1,d2,-,-,h|h⟩
  ·exact Or.inl h
  ·exact Or.inr h
  ·exact CtL.back G L' hc q1 d1 h
  ·exact(CtL.back G L' hc.symm (q2.trans eq) d2 h).symm
 rcases key with⟨r,h⟩|⟨r,h⟩
 ·obtain⟨ω,η,h⟩:=CtL.w G L L' h;exact⟨ω,η,Or.inl h⟩
 ·obtain⟨ω,η,h⟩:=CtL.w G L L' h;exact⟨ω,η,Or.inr h⟩
namespace JG
variable {α γ β δ ω η:S}(w:JG R α γ β δ ω η)(H:YI R V)
include w
theorem ne1:α*ω*(α*γ)≠0:=by have:=w.ne;rwa [QA]at this
theorem e0:α*γ≠0:=QC w.ne1
theorem rμ:α*ω*(α*γ)=α*γ*(η*γ):=by
 rw[QA,←QA ω,w.sq];simp only[QA]
theorem nr:R.N (α*ω):=R.N_mul w.aα.1 w.nω (QB w.ne1)
theorem nμ:R.N (α*γ):=R.N_mul w.aα.1 w.nγ w.e0
theorem t0:η*γ≠0:=QC (w.rμ▸w.ne1)
theorem nt:R.N (η*γ):=R.N_mul w.nη w.nγ w.t0
theorem nV (G:Good R V)(v:V (α*γ)):¬V (η*ω):=by
 have h1:V (α*γ*η):=G.base.YL w.nγ (by rw[QA,←w.rμ];exact w.ne1)
 have h2:V (α*ω):=G.base.YL w.nμ w.ne1;have h3:=w.sq;have sα:ω*α≠0:=by
  have:=w.ne;rw[QA α ω α]at this
  exact QC (QB this)
 intro h;rw[QA]at h1;refine G.ex.D22 γ ω α η v h2 ?_ h w.ωγ w.γω ?_ ?_
 ·exact G.base.YQ w.nμ (w.rμ▸w.ne1)
 ·rintro⟨x,hx⟩;refine w.ωγ ⟨x,R.YE (c:=α) ?_ sα⟩;rw[h3,hx,QA]
 ·rintro⟨x,hx⟩;refine w.γω ⟨x,R.YE (c:=η) ?_ (h3▸sα)⟩;rw[←h3,hx,QA]
theorem s0 (G:Good R V)(v:V (α*γ))(a:S)(ha:R.N a):a*(η*ω)=0∧η*ω*a=0:=by
 by_cases h0:η*ω=0
 ·rw[h0,mul_zero,zero_mul];exact⟨rfl,rfl⟩
 ·exact(G.base.Vs _ a h0 (w.nV G v) ha).symm
theorem rr (G:Good R V)(v:V (α*γ)):α*ω*(α*ω)=0:=by
 rw[QA,←QA ω,w.sq,QA,(w.s0 G v γ w.nγ).1,mul_zero]
theorem tt (G:Good R V)(v:V (α*γ)):η*γ*(η*γ)=0:=by
 rw[QA,←QA γ,←w.sq,←QA,←QA,(w.s0 G v α w.aα.1).2,zero_mul]
include H in
theorem par (G:Good R V)(v:V (α*γ)){ν:S}(h0:ν≠0)(h1:R.Cdm (α*γ) ν)(h2:R.Dmn (α*γ) ν) :
  ν=α*γ∨ν=α*ω*(α*γ):=by
 obtain⟨e,he,e1,e2⟩:=h1;obtain⟨f,hf,f1,f2⟩:=h2;have eα:=YX R he w.e0 e1;have γf:=Y6 R hf w.e0 f1;have rs:∀s,s≠0→ R.N s→ e*s=s→ s*e=s→ s=α*ω:=fun s=>w.r1 e s he eα;have ts:∀s,s≠0→ R.N s→ f*s=s→ s*f=s→ s=η*γ:=fun s=>w.t1 f s hf γf;rcases H.par w.e0 h0 ⟨e,he,e1,e2⟩ ⟨f,hf,f1,f2⟩with⟨s,hs⟩|⟨s,hs⟩|⟨s,hs⟩|⟨s,hs⟩
 ·have s0:α*γ*s≠0:=hs▸h0;by_cases ns:R.N s
  ·right;rw[hs,ts s (QC s0) ns (YR R hf s0 f1) (Y6 R hf s0 (hs▸f2)),w.rμ]
  ·left;rw[hs,R.mul_id ns s0]
 ·have s0:ν*s≠0:=hs▸w.e0;by_cases ns:R.N s
  ·exfalso;have h3:=ts s (QC s0) ns (YR R hf s0 f2) (Y6 R hf s0 (hs▸f1));apply w.ne1;rw[w.rμ,hs,h3,QA,w.tt G v,mul_zero]
  ·left;rw[hs,R.mul_id ns s0]
 ·have s0:s*(α*γ)≠0:=hs▸h0;by_cases ns:R.N s
  ·right;rw[hs,rs s (QB s0) ns (YX R he s0 (hs▸e2)) (YV R he s0 e1)]
  ·left;rw[hs,R.id_mul ns s0]
 ·have s0:s*ν≠0:=hs▸w.e0;by_cases ns:R.N s
  ·exfalso;have h3:=rs s (QB s0) ns (YX R he s0 (hs▸e1)) (YV R he s0 e2);apply w.ne1;rw[hs,h3,←QA,w.rr G v,zero_mul]
  ·left;rw[hs,R.id_mul ns s0]
theorem dia (G:Good R V)(v:V (α*γ))(hz:HZ R V (α*γ)):Dia R α γ β δ ω η where
 aα:=w.aα
 aβ:=w.aβ
 aδ:=w.aδ
 nγ:=w.nγ
 nω:=w.nω
 nη:=w.nη
 eq:=w.eq
 sq:=w.sq
 ne:=w.ne
 ηω:=by
  by_contra h0;refine(hz _ h0 (w.nV G v)).1 ?_;have h1:=w.ne1;rw[QA]at h1;have h2:α*γ*η≠0:=QB (b:=γ) (by rw[QA,←w.rμ];exact w.ne1)
  obtain⟨e,he,e1,e2⟩:=mid R (QC h1);obtain⟨f,hf,f1,f2⟩:=mid R h2;exact⟨e,f,he,hf,e2,by rw[QA,e1],f1,by rw[←QA,f2]⟩
 r1:=w.r1
 t1:=w.t1
 ωγ:=w.ωγ
 γω:=w.γω
 βr:=w.βr
 δt:=w.δt
 uniq:=w.uniq
 into:=by
  intro c hc h0;have c0:=QC h0;have hα:=QB w.e0;have hβ:β≠0:=QB (w.eq▸w.e0);have ab:α≠β:=by
   rintro rfl;refine w.βr (LD.self _ _)
  have h1:=w.ne1;by_cases hv:V (α*ω*c)
  ·by_contra hn;rw[not_or]at hn;have h2:=h1;rw[w.eq,←QA]at h2;exact G.ex.D31 α β c (α*ω) w.nr (G.base.YL w.nγ w.ne)
    (G.base.YL w.aδ.1 h2) hv
    (fun h=>ab (w.aβ.ld hβ w.aα.1 h).symm) (fun h=>ab (w.aα.ld hα w.aβ.1 h))
    (fun h1=>hn.1 (hc.ld c0 w.aα.1 h1)) (fun h1=>hn.1 (w.aα.ld hα hc.1 h1).symm)
    (fun h1=>hn.2 (hc.ld c0 w.aβ.1 h1)) (fun h1=>hn.2 (w.aβ.ld hβ hc.1 h1).symm)
  ·exfalso;obtain⟨e,he,e1⟩:=R.Y9 w.e0;have eα:=YX R he w.e0 e1;have re:=YV R he h1 e1;obtain⟨f,hf,f1,f2⟩:=(hz _ h0 hv).2 ⟨e,he,e1,by rw[←QA,←QA,eα]⟩
   rcases w.par G.base G v c0 ⟨e,he,e1,YR R he h0 re⟩ ⟨f,hf,f1,Y6 R hf h0 f2⟩with h2|h2
   ·exact hc.2 _ _ w.aα.1 w.nγ h2
   ·exact hc.2 _ _ w.nr w.nμ h2
end JG
theorem NB (G:Good R V)(W:KM R V):NA R V:=by
 intro α γ β δ aα aβ nγ nδ eq v nl nd hz;obtain⟨ω,η,h|h⟩:=W α γ β δ aα aβ nγ nδ eq v nl nd
 ·exact⟨ω,η,Or.inl (h.dia G v hz)⟩
 ·exact⟨ω,η,Or.inr (h.dia G (eq▸v) (eq▸hz))⟩
theorem XN (G:Good R V)(W:KM R V):∀z μ a c b d,z≠0→ ¬V z → V μ→ R.Cdm z μ→ R.Dmn z μ→ R.N a→ R.N b→ R.N c→ R.N d→ a*c=μ→ b*d=μ → ¬R.YD (a,c) (b,d)→ ∀ν,V ν→ R.N ν→ R.Cdm z ν→ R.Dmn z ν→ ν=μ:=by
 intro z μ a c b d z0 hz v h1 h2 na nb nc nd h3 h4 nl ν vν nν h5 h6;have H:=G.base;have μ0:=H.V0 _ v;obtain⟨d',D,-,hd⟩:=H.len;obtain⟨α,γ,aα,nγ,k1,l1⟩:=LI hd _ a c le_rfl na nc (h3▸μ0);obtain⟨β,δ,aβ,nδ,k2,l2⟩:=LI hd _ b d le_rfl nb nd (h4▸μ0);rw[h3]at k1;rw[h4]at k2;subst k1;have ids:∀x y:S,z≠0→ R.Cdm z x→ R.Cdm z y→ R.Cdm x y:=by
  rintro x y - ⟨e,he,e1,e2⟩ ⟨e',he',e3,e4⟩;have h:e*e'≠0:=fun h=>z0 (by rw[←e1,←e3,←QA,h,zero_mul])
  have:e=e':=(R.mul_id he' h).symm.trans (R.id_mul he h)
  exact⟨e,he,e2,this▸e4⟩
 have ids':∀x y:S,z≠0→ R.Dmn z x→ R.Dmn z y→ R.Dmn x y:=by
  rintro x y - ⟨e,he,e1,e2⟩ ⟨e',he',e3,e4⟩;have h:e'*e≠0:=fun h=>z0 (by rw[←e1,←e3,QA,h,mul_zero])
  have:e=e':=(R.id_mul he' h).symm.trans (R.mul_id he h)
  exact⟨e,he,e2,this▸e4⟩
 have cz:R.Cdm z z:=by obtain⟨e,he,e1,-⟩:=h1;exact⟨e,he,e1,e1⟩
 have dz:R.Dmn z z:=by obtain⟨e,he,e1,-⟩:=h2;exact⟨e,he,e1,e1⟩
 have nd':KF R (α*γ):=by
  have hne:z≠α*γ:=fun h=>hz (h▸v);obtain⟨e,he,e1,e2⟩:=h1;obtain⟨f,hf,f1,f2⟩:=h2;rcases H.par μ0 z0 ⟨e,he,e2,e1⟩ ⟨f,hf,f2,f1⟩with⟨s,hs⟩|⟨s,hs⟩|⟨s,hs⟩|⟨s,hs⟩
  ·have s0:α*γ*s≠0:=hs▸z0;have ns:R.N s:=by
    by_contra ns;exact hne (hs.trans (R.mul_id ns s0))
   exact⟨f,s,hf,ns,YR R hf s0 f2,Y6 R hf s0 (hs▸f1),Or.inr s0⟩
  ·have s0:z*s≠0:=hs▸μ0;by_cases ns:R.N s
   ·exact(s0 (H.Vs z s z0 hz ns).1).elim
   ·exact(hne (hs.trans (R.mul_id ns s0)).symm).elim
  ·have s0:s*(α*γ)≠0:=hs▸z0;have ns:R.N s:=by
    by_contra ns;exact hne (hs.trans (R.id_mul ns s0))
   exact⟨e,s,he,ns,YX R he s0 (hs▸e1),YV R he s0 e2,Or.inl s0⟩
  ·have s0:s*z≠0:=hs▸μ0;by_cases ns:R.N s
   ·exact(s0 (H.Vs z s z0 hz ns).2).elim
   ·exact(hne (hs.trans (R.id_mul ns s0)).symm).elim
 have fin:∀{α γ β δ ω η:S},JG R α γ β δ ω η→ V (α*γ)→ R.Cdm z (α*γ)→ R.Dmn z (α*γ) → ν=α*γ:=by
  intro α γ β δ ω η w v h1 h2;rcases w.par H G v (H.V0 _ vν) (ids _ _ z0 h1 h5) (ids' _ _ z0 h2 h6)with h|h
  ·exact h
  rcases w.par H G v z0 (ids _ _ z0 h1 cz) (ids' _ _ z0 h2 dz)with h'|h'
  ·exact(hz (h'▸v)).elim
  ·exact(hz (h'▸h▸vν)).elim
 have nl':¬R.YD (α,γ) (β,δ):=fun h=>nl ((l1.trans _ _ _ h).trans _ _ _ l2.symm);obtain⟨ω,η,h|h⟩:=W α γ β δ aα aβ nγ nδ k2.symm v nl' nd'
 ·exact fin h v h1 h2
 ·rw[←k2];exact fin h (k2▸v) (k2▸h1) (k2▸h2)
end D2q
end Ray
namespace Ray
section D2r
variable {S:Type} [SemigroupWithZero S]{R:Ray S}{V:S→ Prop}
theorem Good.UZ (G:Good R V):KI R V:=fun _ _ _ _ _ h _=>(ldi G h.toCt h.gen h.ne').symm
theorem Good.LA (G:Good R V):KM R V:=Ray.LA G G.UZ G.op.UZ
theorem Good.NB (G:Good R V):NA R V:=Ray.NB G G.LA
theorem Good.uni (G:Good R V):∀z μ a c b d,z≠0→ ¬V z → V μ→ R.Cdm z μ→ R.Dmn z μ→ R.N a→ R.N b→ R.N c→ R.N d→ a*c=μ→ b*d=μ → ¬R.YD (a,c) (b,d)→ ∀ν,V ν→ R.N ν→ R.Cdm z ν→ R.Dmn z ν→ ν=μ:=XN G G.LA
end D2r
end Ray
namespace Ray
section HelperS
variable {S:Type} [SemigroupWithZero S]{R:Ray S}{V:S→ Prop}
theorem YI.nil' (H:YI R V){g x l:S}(h:x=g*x*l)(h0:x≠0)(hN:R.N g∨R.N l):False:=by
 by_cases hx:R.N x
 ·exact H.nil h h0 hx hN
 ·apply hx;have h1:g*x*l≠0:=h▸h0;have h2:=QB h1;rw[R.mul_id hx h2]at h h1;rw[h];rcases hN with h3|h3
  ·exact JB R h3 h1
  ·exact J5 R h3 h1
theorem YI.TY (H:YI R V){g x:S}(h:x=g*x)(h0:x≠0)(hN:R.N g):False:=by
 obtain⟨e,he,h1⟩:=R.Y3 h0;exact H.nil' (l:=e) (by rw[←h,h1]) h0 (Or.inl hN)
theorem YI.TZ (H:YI R V){l x:S}(h:x=x*l)(h0:x≠0)(hN:R.N l):False:=by
 obtain⟨e,he,h1⟩:=R.Y9 h0;exact H.nil' (g:=e) (by rw[h1,←h]) h0 (Or.inr hN)
theorem LO (H:YI R V){e a b:S}(he:¬R.N e)(ha:e*a=a)(ha':a*e=a)
  (hb:e*b=b)(hb':b*e=b):a*b=b*a:=by
 obtain⟨d,D,-,hd⟩:=H.len;by_cases ha0:a=0
 ·rw[ha0,zero_mul,mul_zero]
 by_cases hb0:b=0
 ·rw[hb0,zero_mul,mul_zero]
 have hid:∀a:S,a≠0→ e*a=a→ a*e=a→ ¬R.N a→ a=e:=fun a h0 h1 h2 h3=>by
  have:=R.id_mul h3 (b:=e) (by rwa [h2])
  rw[←h2,this]
 rcases H.gen e he with⟨r,hr,hr0,h1,h2,h3⟩|h3
 ·have key:∀(n:ℕ) (u v:S),d u≤ n→ u≠0→ e*u=u→ u*e=u→ e*v=v→ v*e=v → r*v=v*r→ u*v=v*u:=by
   intro n
   induction n with
   | zero =>
    intro u v hn h0 h4 h5 h6 h7 h8;by_cases hu:R.N u
    ·rcases h3 u h0 hu h4 h5 with rfl|⟨⟨g,hg⟩,-⟩
     ·exact h8
     ·by_cases hgN:R.N g
      ·have:=(hd r g hr hgN (hg▸h0)).2
       rw[←hg]at this;omega
      ·rw[R.mul_id hgN (hg▸h0)]at hg;rw[hg];exact h8
    ·rw[hid u h0 h4 h5 hu,h6,h7]
   | succ n ih =>
    intro u v hn h0 h4 h5 h6 h7 h8;by_cases hu:R.N u
    ·rcases h3 u h0 hu h4 h5 with rfl|⟨⟨g,hg⟩,-⟩
     ·exact h8
     ·by_cases hgN:R.N g
      ·have h9:=(hd r g hr hgN (hg▸h0)).2;rw[←hg]at h9;have hg0:r*g≠0:=hg▸h0;have h10:=ih g v (by omega) (QC hg0) (YR R he hg0 h2)
        (Y6 R he hg0 (hg▸h5)) h6 h7 h8
       rw[hg,QA,h10,←QA,h8,QA]
      ·rw[R.mul_id hgN (hg▸h0)]at hg;rw[hg];exact h8
    ·rw[hid u h0 h4 h5 hu,h6,h7]
  exact key _ a b le_rfl ha0 ha ha' hb hb' (key _ b r le_rfl hb0 hb hb' h1 h2 rfl).symm
 ·rw[h3 a ha0 ha ha',hb,hb']
theorem NW (H:YI R V){u u' w w' θ e:S}(he:¬R.N e)(h1:e*θ=θ)(h2:θ*e=θ)
  (h:u*w=u'*w')(h0:u*w≠0)(h3:u*e=u)(h3':u'*e=u')
  (hk:LD u u'):u*θ*w=u'*θ*w':=by
 obtain⟨k,rfl⟩:=hk;have h4:u*(k*w')≠0:=by rwa [←QA,←h]
 have h5:w=k*w':=R.YH (by rw[h,QA]) h0
 have h6:u*k≠0:=QB (b:=w') (by rwa [QA])
 have h7:=LO H he h1 h2 (YR R he h6 h3) (Y6 R he h6 h3');rw[h5,QA u θ,←QA θ,h7];simp only[QA]
theorem TB (H:YI R V){u u' w w' θ e:S}(he:¬R.N e)(hθ:R.N θ)(h1:e*θ=θ)(h2:θ*e=θ)
  (h:u*w=u'*w')(h0:u*w≠0)(h3:u*e=u)(h3':u'*e=u')(h4:e*w=w)(h4':e*w'=w')
  (h5:u*θ*w≠0)(h5':u'*θ*w'≠0)(hk:RD u u'):u*θ*w=u'*θ*w':=by
 obtain⟨g,rfl⟩:=hk;have h0':g*u*w'≠0:=h▸h0;obtain⟨f,hf,h6⟩:=R.Y3 (QC h0);have h6':w'*f=w':=by
  refine Y6 R hf h0' ?_;rw[←h,QA,h6]
 obtain⟨c,hc,h7⟩:=R.Y9 (QB h0);have hgu:=QB h0';have h7':c*(g*u)=g*u:=YX R hc h0' (by rw[←h,←QA,h7])
 have hg1:c*g=g:=YX R hc hgu h7';have hg2:g*c=g:=YV R hc hgu h7;rcases H.par (QC h0) (QC h0') ⟨e,he,h4,h4'⟩ ⟨f,hf,h6,h6'⟩with
  ⟨l,hl⟩|⟨l,hl⟩|⟨k,hk⟩|⟨k,hk⟩
 ·
  by_cases hN:R.N g∨R.N l
  ·exact(H.nil' (x:=u*w) (g:=g) (l:=l) (by rw[QA,QA,←hl,←QA,←h]) h0 hN).elim
  ·rw[not_or]at hN;rw[hl,R.mul_id hN.2 (hl▸QC h0'),R.id_mul hN.1 hgu]
 ·
  have h8:w'*l≠0:=hl▸QC h0;have l1:f*l=l:=YR R hf h8 h6';have l2:l*f=l:=Y6 R hf h8 (hl▸h6);have e1:u*w'*l=g*(u*w'):=by rw[QA,←hl,h,QA]
  have e0:u*w'≠0:=by
   have:=h0;rw[hl,←QA]at this;exact QB this
  have s0:u*θ*w'≠0:=by
   have:=h5;rw[hl,←QA]at this;exact QB this
  have c1:c*(u*w')=u*w':=by rw[←QA,h7]
  have c2:c*(u*θ*w')=u*θ*w':=by rw[←QA,←QA,h7]
  have d1:u*w'*f=u*w':=by rw[QA,h6']
  have d2:u*θ*w'*f=u*θ*w':=by rw[QA,h6']
  suffices hh:u*θ*w'*l=g*(u*θ*w') by rw[hl,←QA,hh];simp only[QA]
  rcases H.par e0 s0 ⟨c,hc,c1,c2⟩ ⟨f,hf,d1,d2⟩with⟨k,hk⟩|⟨k,hk⟩|⟨k,hk⟩|⟨k,hk⟩
  ·have k0:u*w'*k≠0:=hk▸s0
   have:=LO H hf l1 l2 (YR R hf k0 d1) (Y6 R hf k0 (hk▸d2))
   rw[hk,QA,←this,←QA,e1,QA]
  ·refine(H.nil' (x:=w') (g:=θ) (l:=k) (R.YH (a:=u) ?_ e0) (QC e0)
    (Or.inl hθ)).elim
   rw[←QA,←QA];exact hk
  ·have k0:k*(u*w')≠0:=hk▸s0
   have:=LO H hc hg1 hg2 (YX R hc k0 (hk▸c2)) (YV R hc k0 c1)
   rw[hk,QA,e1,←QA,←this,QA]
  ·refine(H.nil' (x:=u) (g:=k) (l:=θ) (R.YE (c:=w') ?_ e0) (QB e0)
    (Or.inr hθ)).elim
   simpa only[QA]using hk
 ·
  have e1:u=g*u*k:=R.YE (c:=w) (by rw[QA,←hk];exact h) h0
  by_cases hN:R.N g∨R.N k
  ·exact(H.nil' e1 (QB h0) hN).elim
  ·rw[not_or]at hN;rw[hk,R.id_mul hN.2 (hk▸QC h0'),R.id_mul hN.1 hgu]
 ·
  refine NW H he h1 h2 h h0 h3 h3' ⟨k,(R.YE (c:=w') ?_ ?_).symm⟩
  ·rw[QA,←hk,h]
  ·rwa [QA,←hk]
theorem T1 (H:YI R V){u u' w w' θ e:S}(he:¬R.N e)(hθ:R.N θ)(h1:e*θ=θ)(h2:θ*e=θ)
  (h:u*w=u'*w')(h0:u*w≠0)(h5:u*θ*w≠0)(h5':u'*θ*w'≠0) :
  u*θ*w=u'*θ*w':=by
 have h0':u'*w'≠0:=h▸h0;have h3:u*e=u:=YV R he (QB h5) h1;have h3':u'*e=u':=YV R he (QB h5') h1;have h4:e*w=w:=YR R he (QC (a:=u) (by rwa [←QA])) h2
 have h4':e*w'=w':=YR R he (QC (a:=u') (by rwa [←QA])) h2
 obtain⟨c,hc,h6,h7⟩:=KW h h0;rcases H.par (QB h0) (QB h0') ⟨c,hc,h6,h7⟩ ⟨e,he,h3,h3'⟩with
  k|k|k|k
 ·exact NW H he h1 h2 h h0 h3 h3' k
 ·exact(NW H he h1 h2 h.symm h0' h3' h3 k).symm
 ·exact TB H he hθ h1 h2 h h0 h3 h3' h4 h4' h5 h5' k
 ·exact(TB H he hθ h1 h2 h.symm h0' h3' h3 h4' h4 h5' h5 k).symm
theorem UK (H:YI R V){u w θ e:S}(he:¬R.N e)(hθ:R.N θ)(h1:e*θ=θ)(h2:θ*e=θ)
  (h0:u*w≠0)(h5:u*θ*w≠0) :
  (∃c k,¬R.N c∧R.N k∧c*k=k∧k*c=k∧c*(u*w)=u*w∧u*θ*w=k*(u*w)) ∨
  (∃f k,¬R.N f∧R.N k∧f*k=k∧k*f=k∧u*w*f=u*w∧u*θ*w=u*w*k):=by
 obtain⟨c,hc,h7⟩:=R.Y9 (QB h0);obtain⟨f,hf,h6⟩:=R.Y3 (QC h0);have c1:c*(u*w)=u*w:=by rw[←QA,h7]
 have c2:c*(u*θ*w)=u*θ*w:=by rw[←QA,←QA,h7]
 have d1:u*w*f=u*w:=by rw[QA,h6]
 have d2:u*θ*w*f=u*θ*w:=by rw[QA,h6]
 rcases H.par h0 h5 ⟨c,hc,c1,c2⟩ ⟨f,hf,d1,d2⟩with⟨k,hk⟩|⟨k,hk⟩|⟨k,hk⟩|⟨k,hk⟩
 ·have k0:u*w*k≠0:=hk▸h5;refine Or.inr ⟨f,k,hf,?_,YR R hf k0 d1,Y6 R hf k0 (hk▸d2),d1,hk⟩;by_contra hN;rw[R.mul_id hN k0]at hk;exact H.TZ (R.YE hk h5).symm (QB h0) hθ
 ·refine(H.nil' (x:=w) (g:=θ) (l:=k) (R.YH (a:=u) ?_ h0) (QC h0)
   (Or.inl hθ)).elim
  rw[←QA,←QA];exact hk
 ·have k0:k*(u*w)≠0:=hk▸h5;refine Or.inl ⟨c,k,hc,?_,YX R hc k0 (hk▸c2),YV R hc k0 c1,c1,hk⟩;by_contra hN;rw[R.id_mul hN k0]at hk;exact H.TZ (R.YE hk h5).symm (QB h0) hθ
 ·refine(H.nil' (x:=u) (g:=k) (l:=θ) (R.YE (c:=w) ?_ h0) (QB h0)
   (Or.inr hθ)).elim
  simpa only[QA]using hk
theorem Z8 (H:YI R V){u w θ e:S}(he:¬R.N e)(hθ:R.N θ)(h1:e*θ=θ)(h2:θ*e=θ)
  (h0:u*w≠0)(h5:u*θ*w≠0):KF R (u*w)∧V (u*w):=by
 rcases UK H he hθ h1 h2 h0 h5 with⟨c,k,hc,hk,k1,k2,-,h⟩|⟨c,k,hc,hk,k1,k2,-,h⟩
 ·exact⟨⟨c,k,hc,hk,k1,k2,Or.inl (h▸h5)⟩,H.YQ hk (h▸h5)⟩
 ·exact⟨⟨c,k,hc,hk,k1,k2,Or.inr (h▸h5)⟩,H.YL hk (h▸h5)⟩
theorem Sh.l {T:S→ Prop}{θ ρ t x:S}(h:Sh T θ ρ t)(h0:x*t≠0):Sh T θ (x*ρ) (x*t):=by
 obtain⟨-,u,a,v,ha,rfl,rfl⟩:=h;exact⟨h0,x*u,a,v,ha,by simp only[QA],by simp only[QA]⟩
theorem Sh.r {T:S→ Prop}{θ ρ t x:S}(h:Sh T θ ρ t)(h0:t*x≠0):Sh T θ (ρ*x) (t*x):=by
 obtain⟨-,u,a,v,ha,rfl,rfl⟩:=h;exact⟨h0,u,a,v*x,ha,by simp only[QA],by simp only[QA]⟩
theorem Sh.arrow {T:S→ Prop}{θ b t:S}(hb:R.Q9 b)(hb0:b≠0)(hT:∀a,T a→ R.Q9 a)
  (h:Sh T θ b t):T b:=by
 obtain⟨-,u,a,v,ha,h1,-⟩:=h;have h2:u*a*v≠0:=h1▸hb0;have h3:=QB h2;have hu:¬R.N u:=fun hu=>hb.2 u (a*v) hu (JB R (hT a ha).1 (QC
  (a:=u) (by rwa [←QA]))) (by rw[h1,QA])
 have hv:¬R.N v:=fun hv=>hb.2 (u*a) v (J5 R (hT a ha).1 h3) hv h1;rw[h1,R.mul_id hv h2,R.id_mul hu h3];exact ha
def LP (T:S→ Prop)(θ s:S)(p:S × S):Prop :=(∃t,Sh T θ p.1 t∧t*p.2=s)∨(∃t,Sh T θ p.2 t∧p.1*t=s)
theorem WR {T:S→ Prop}{θ β δ s ω:S}{d:S→ ℕ}{n:ℕ}(hs:s≠0)
  (hd:∀a b,R.N a→ R.N b→ a*b≠0→ d a < d (a*b)∧d b < d (a*b))
  (hmain:β*δ≠0→ ∀t a,Sh T θ (β*δ) t→ R.N a→ a*t=0∧t*a=0)
  (ih:∀b c t,R.N b→ R.N c→ b*c≠0→ d (b*c) < n→ Sh T θ (b*c) t→ LP T θ t (b,c)∨(b=β∧c=δ))
  (hω:ω≠0)(hn:d ω≤ n){p q:S × S}(h:R.YD p q) :
  p.1*p.2=q.1*q.2∧(p.1*p.2=ω→ (LP T θ s p↔LP T θ s q)):=by
 induction h with
 | rel p q h =>
  obtain⟨a,b,c,ha,hb,hc,rfl,rfl⟩:=h;refine⟨(QA _ _ _).symm,fun h1=>?_⟩;simp only at h1;have h2:a*(b*c)≠0:=h1▸hω;have h3:a*b*c≠0:=by rwa [QA]
  have hbc:=QC h2;have hab:=QB h3;have l1:=(hd a (b*c) ha (R.N_mul hb hc hbc) h2).2;have l2:=(hd (a*b) c (R.N_mul ha hb hab) hc h3).1;rw[h1]at l1;rw[QA,h1]at l2;constructor
  ·rintro(⟨t,ht,e⟩|⟨t,ht,e⟩)
   ·simp only at ht e
    have:t*b≠0:=QB (b:=c) (by rwa [QA,e])
    exact Or.inl ⟨t*b,ht.r this,by simp only[QA,e]⟩
   ·simp only at ht e;rcases ih b c t hb hc hbc (by omega) ht with(⟨t1,h4,h5⟩|⟨t1,h4,h5⟩)|⟨rfl,rfl⟩
    ·simp only at h4 h5
     have:a*t1≠0:=QB (b:=c) (by rwa [QA,h5,e])
     exact Or.inl ⟨a*t1,h4.l this,by simp only[QA,h5,e]⟩
    ·simp only at h4 h5;exact Or.inr ⟨t1,h4,by simp only[QA,h5,e]⟩
    ·exact(hs (e▸(hmain hbc t a ht ha).1)).elim
  ·rintro(⟨t,ht,e⟩|⟨t,ht,e⟩)
   ·simp only at ht e;rcases ih a b t ha hb hab (by omega) ht with(⟨t1,h4,h5⟩|⟨t1,h4,h5⟩)|⟨rfl,rfl⟩
    ·simp only at h4 h5;exact Or.inl ⟨t1,h4,by simp only[←QA,h5,e]⟩
    ·simp only at h4 h5
     have:t1*c≠0:=QC (a:=a) (by rwa [←QA,h5,e])
     exact Or.inr ⟨t1*c,h4.r this,by simp only[←QA,h5,e]⟩
    ·exact(hs (e▸(hmain hab t c ht hc).2)).elim
   ·simp only at ht e
    have:b*t≠0:=QC (a:=a) (by rwa [←QA,e])
    exact Or.inr ⟨b*t,ht.l this,by simp only[←QA,e]⟩
 | refl p=>exact⟨rfl,fun _=>Iff.rfl⟩
 | symm p q _ ih=>exact⟨ih.1.symm,fun h=>(ih.2 (ih.1.trans h)).symm⟩
 | trans p q r _ _ ih1 ih2 =>
  exact⟨ih1.1.trans ih2.1,fun h=>(ih1.2 h).trans (ih2.2 (ih1.1.symm.trans h))⟩
theorem XO (H:YI R V){T:S→ Prop}{θ β δ e:S}(he:¬R.N e)(h1:e*θ=θ)
  (hT:∀a,T a→ R.Q9 a∧e*a=a)
  (hmain:β*δ≠0→ ∀t a,Sh T θ (β*δ) t→ R.N a→ a*t=0∧t*a=0)
  (hid:∀a v ρ σ,T a→ R.N ρ→ R.N σ→ a*v=ρ*σ→ ρ*σ≠0→ θ*a*v≠0 → LP T θ (θ*a*v) (ρ,σ)∨(ρ=β∧σ=δ))
  (hess:∀u a v ρ σ,R.N u→ T a→ R.N ρ→ R.N σ→ u*a*v=ρ*σ→ ρ*σ≠0→ u*θ*a*v≠0 → ¬R.YD (u,a*v) (ρ,σ)→ False) :
  ∀ρ σ s,R.N ρ→ R.N σ→ ρ*σ≠0→ Sh T θ (ρ*σ) s→ LP T θ s (ρ,σ)∨(ρ=β∧σ=δ):=by
 obtain⟨d,D,-,hd⟩:=H.len
 suffices hh:∀(n:ℕ) ρ σ s,d (ρ*σ)≤ n→ R.N ρ→ R.N σ→ ρ*σ≠0→ Sh T θ (ρ*σ) s → LP T θ s (ρ,σ)∨(ρ=β∧σ=δ)from fun ρ σ s=>hh _ ρ σ s le_rfl
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  intro ρ σ s hn hρ hσ h0 hsh;obtain⟨hs,u,a,v,ha,e1,rfl⟩:=hsh;by_cases hu:R.N u
  ·by_cases hl:R.YD (u,a*v) (ρ,σ)
   ·have h2:=(WR (n:=d (ρ*σ)) hs hd hmain
     (fun b c t hb hc h3 h4 h5=>ih _ (lt_of_lt_of_le h4 hn) b c t le_rfl hb hc h3 h5) h0 le_rfl hl).2
     (by simp only[←QA];exact e1.symm)
    refine Or.inl (h2.1 (Or.inr ⟨θ*a*v,⟨?_,e,a,v,ha,?_,?_⟩,?_⟩))
    ·refine QC (a:=u) ?_;simpa only[QA]using hs
    ·rw[(hT a ha).2]
    ·rw[h1]
    ·simp only[QA]
   ·exact(hess u a v ρ σ hu ha hρ hσ e1.symm h0 hs hl).elim
  ·have e2:u*a=a:=R.id_mul hu (QB (e1▸h0));have e3:u*θ=θ:=R.id_mul hu (QB (QB hs));rw[e2]at e1;rw[e3]at hs ⊢;exact hid a v ρ σ ha hρ hσ e1.symm h0 hs
theorem TL (H:YI R V){T:S→ Prop}{z θ β δ e:S}(he:¬R.N e)(hθ:R.N θ)(h1:e*θ=θ)
  (h2:θ*e=θ)(hT:∀a,T a→ R.Q9 a∧e*a=a)
  (hE:∀a b w,T a→ T b→ θ*a*w*b=0)
  (hz:∀u a w,T a→ R.N u→ u*a*w=0→ u*θ*a*w≠0→ u=β∧a=δ∧¬R.N w)
  (hmain:β*δ≠0→ ∀t a,Sh T θ (β*δ) t→ R.N a→ a*t=0∧t*a=0)
  (hβ:R.Q9 β)
  (hid:∀a v ρ σ,T a→ R.N ρ→ R.N σ→ a*v=ρ*σ→ ρ*σ≠0→ θ*a*v≠0 → LP T θ (θ*a*v) (ρ,σ)∨(ρ=β∧σ=δ))
  (hess:∀u a v ρ σ,R.N u→ T a→ R.N ρ→ R.N σ→ u*a*v=ρ*σ→ ρ*σ≠0→ u*θ*a*v≠0 → ¬R.YD (u,a*v) (ρ,σ)→ False)
  (hm:(β*δ≠0∧Sh T θ (β*δ) z∧(∀t,Sh T θ β t→ t*δ=0)∧(∀t,Sh T θ δ t→ β*t=0)) ∨
  (β*δ=0∧(((∃t,Sh T θ δ t∧β*t=z)∧∀t,Sh T θ β t→ t*δ=0) ∨
   ((∃t,Sh T θ β t∧t*δ=z)∧∀t,Sh T θ δ t→ β*t=0)))) :
  YW R z T θ β δ where
 arr a ha:=(hT a ha).1
 nθ:=hθ
 uniq:=by
  rintro ρ s s' h0 ⟨hs,u,a,v,ha,rfl,rfl⟩ ⟨hs',u',a',v',ha',h3,rfl⟩;rw[QA u a v]at h0 h3;rw[QA u' a' v']at h3;rw[QA (u*θ) a v]at hs ⊢;rw[QA (u'*θ) a' v']at hs' ⊢;exact T1 H he hθ h1 h2 h3 h0 hs hs'
 zl:=by
  rintro ρ σ s hρ hσ h0 h3 h4 ⟨hs,u,a,v,ha,rfl,rfl⟩ h5;rw[QA]at h0 h5;by_cases hu:R.N u
  ·exact absurd (J5 R hσ (QC h5)) (hz u a (v*σ) ha hu h0 h5).2.2
  ·rw[R.id_mul hu (QB h3)]at h0;rw[R.id_mul hu (QB (QB hs)),QA,h0,mul_zero]at h5;exact absurd rfl h5
 zr:=by
  rintro ρ σ s hρ hσ h0 h3 h4 ⟨hs,u,a,v,ha,rfl,rfl⟩ h5;simp only[←QA]at h0 h5;have hρu:ρ*u≠0:=QB (QB (QB h5));obtain⟨h6,rfl,h7⟩:=hz (ρ*u) a v ha (JB R hρ hρu) h0 h5;have hu:¬R.N u:=fun hu=>hβ.2 ρ u hρ hu h6.symm;rw[R.mul_id hu hρu]at h6;exact⟨h6,by rw[R.mul_id h7 h4,R.id_mul hu (QB h4)]⟩
 leib ρ σ s hρ hσ h0 hs:=by
  rcases XO H he h1 hT hmain hid hess ρ σ s hρ hσ h0 hs with(h|h)|h
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr h)
 once:=by
  rintro ρ σ t t' - - ⟨hs,u,a,v,ha,rfl,rfl⟩ ⟨hs',u',a',v',ha',rfl,rfl⟩;have h3:u*θ*a*v*(u'*a'*v')=u*(θ*a*(v*u')*a')*v':=by simp only[QA]
  have h4:u*θ*a*v*(u'*θ*a'*v')=u*(θ*(a*(v*u')*θ)*a')*v':=by simp only[QA]
  rw[h3,hE a a' _ ha ha',mul_zero,zero_mul,h4];refine⟨Or.inl rfl,?_⟩;by_cases h5:a*(v*u')*θ=0
  ·rw[h5,mul_zero,zero_mul,mul_zero,zero_mul]
  ·have h6:=QB h5;have h7:e*(a*(v*u'))=a*(v*u'):=by rw[←QA,(hT a ha).2]
   rw[LO H he h7 (YV R he h5 h1) h1 h2,QA θ (θ*_) a',←QA θ a,hE a a' _ ha ha',mul_zero,mul_zero,zero_mul]
 main:=hm
end HelperS
end Ray
namespace Ray
section HelperS2
variable {S:Type} [SemigroupWithZero S]{R:Ray S}{V:S→ Prop}
theorem KG (H:YI R V){u:S}(hu:R.N u)(h0:u≠0):∃c u0,R.Q9 c∧u=c*u0 ∧∀w,R.N w→ u*w≠0→ R.N (u0*w)∧R.YD (u,w) (c,u0*w):=by
 rcases H.last hu h0 with h|⟨s,q,hs,hq,rfl⟩
 ·obtain⟨e,he,h1⟩:=R.Y3 h0;refine⟨u,e,h,h1.symm,fun w hw h2=>?_⟩;rw[YR R he h2 h1];exact⟨hw,Relation.EqvGen.refl _⟩
 ·refine⟨s,q,hs,rfl,fun w hw h2=>⟨R.N_mul hq hw ?_,(JE R hs.1 hq hw).symm⟩⟩;rw[QA]at h2;exact QC h2
namespace JG
variable {α γ β δ ω η:S}(D:JG R α γ β δ ω η)
include D
theorem NG:α*ω*α≠0:=QB D.ne
theorem PQ:α*ω≠0:=QB D.NG
theorem JH:α*γ≠0:=by
 have:=D.ne;rw[QA]at this;exact QC this
theorem LG:R.N (α*ω):=JB R D.aα.1 D.PQ
theorem NM:α≠β:=by
 rintro rfl;exact D.βr (LD.self _ _)
theorem NH (H:YI R V):¬LD α β:=fun h=>D.NM (D.aβ.ld (QB (D.eq▸D.JH)) D.aα.1 h).symm
theorem PM (H:YI R V):¬LD β α:=fun h=>D.NM (D.aα.ld (QB D.JH) D.aβ.1 h)
theorem ZG (H:YI R V):¬RD γ δ:=fun h=>by
 have h1:=D.aδ.rd (QC (D.eq▸D.JH)) D.nγ h;exact D.NM (R.YE (c:=γ) (by rw[D.eq,h1]) D.JH)
theorem ZH (H:YI R V):¬RD δ γ:=by
 rintro⟨k,hk⟩;exact D.NH H ⟨k,(R.YE (c:=δ) (by rw[QA,←hk,D.eq]) (by rw[QA,←hk];exact D.JH)).symm⟩
theorem PR:∃e,¬R.N e∧e*α=α∧α*ω*e=α*ω:=by
 obtain⟨e,he,h1,h2⟩:=mid R D.NG;exact⟨e,he,h2,h1⟩
theorem LE:α*ω*(α*γ)=α*γ*(η*γ):=by
 rw[QA,←QA ω,D.sq];simp only[QA]
theorem NC {w e:S}(he:¬R.N e)(h1:e*α=α)(h0:α*w≠0)(h2:α*w*e=α*w):w=ω :=R.YH (D.r1 e _ he h1 h0 (JB R D.aα.1 h0) (by rw[←QA,h1]) h2) h0
theorem Z9 (H:YI R V):α*ω*(α*ω)=0:=by
 by_contra h0;obtain⟨e,he,h1,h2⟩:=D.PR;exact H.TY (D.r1 e _ he h1 h0 (JB R D.LG h0) (by simp only[←QA,h1])
  (by rw[QA,h2])).symm D.PQ D.LG
theorem T3:¬RD α η:=by
 rintro⟨k,hk⟩;have h0:α*γ*(k*(α*γ))≠0:=by
  have:=D.ne;rwa [QA,D.LE,hk,QA k]at this
 rw[←QA]at h0;obtain⟨e,he,h1,h2⟩:=mid R (QB h0);obtain⟨e',he',h1',h2'⟩:=mid R h0;have h3:e'*α=α:=YX R he' (QC h0) h2';rw[QA α]at h0 h1';exact D.ωγ ⟨k,(D.NC he' h3 (QB h0) h1').symm⟩
theorem T4 (H:YI R V):¬RD η α:=by
 intro h;have h1:=D.aα.rd (QB D.JH) D.nη h;have h0:=D.ne;rw[QA,D.LE,←h1]at h0;obtain⟨e',he',h1',h2'⟩:=mid R h0;have h3:e'*α=α:=YX R he' (QC h0) h2';exact D.ωγ (D.NC he' h3 (QB h0) h1'▸LD.rfl' R (QC D.JH))
theorem L6 (H:YI R V):V (α*ω*α):=H.YL D.nγ D.ne
theorem L7 (H:YI R V):V (ω*α):=by
 have:=D.L6 H;rw[QA]at this;exact H.V_r this
theorem TM (H:YI R V):V (ω*β):=by
 have h:α*(ω*β*δ)≠0:=by
  have:=D.ne;rw[QA,D.eq]at this;simpa only[QA]using this
 exact H.V_l (H.YQ D.aα.1 h)
theorem WS (hG:Good R V){a:S}(ha:R.N a):η*ω*a=0:=by
 by_contra h;have H:=hG.base;have h1:V (η*ω):=H.YL ha h;have h2:V (α*γ):=by
  have:=D.ne;rw[QA]at this;exact H.YQ D.LG this
 have h3:V (η*γ):=by
  have:=D.ne;rw[QA,D.LE]at this
  exact H.YQ (JB R D.aα.1 D.JH) this
 exact hG.ex.D22 γ ω α η h2 (H.V_l (D.L6 H)) h3 h1 D.ωγ D.γω D.T3 (D.T4 H)
theorem s_W (hG:Good R V){u:S}(h0:u*(α*ω)*α≠0):∃g,ω=g*u:=by
 by_contra hc;have H:=hG.base;have h1:u*(α*γ)*η≠0:=by
  have e:u*(α*γ)*η=u*(α*ω)*α:=by simp only[QA,D.sq]
  rwa [e]
 have h2:V (u*(α*γ)):=H.YL D.nη h1;have h3:V (u*α):=by have:=h2;rw[←QA]at this;exact H.V_l this
 have h4:V (u*β):=by have:=h2;rw[D.eq,←QA]at this;exact H.V_l this
 refine hG.ex.D22 α β u ω h3 h4 (D.L7 H) (D.TM H) (D.NH H) (D.PM H) hc ?_;rintro⟨g,rfl⟩;apply h0;have e:g*ω*(α*ω)*α=g*(γ*(η*ω*α)):=by
  have:ω*(α*(ω*α))=γ*(η*(ω*α)):=by rw[←QA,D.sq,QA]
  simp only[QA,this]
 rw[e,D.WS hG D.aα.1,mul_zero,mul_zero]
theorem T5 (hG:Good R V){u w:S}(h:u*α*w=0)(h0:u*(α*ω)*α*w≠0):False:=by
 obtain⟨g,hg⟩:=D.s_W hG (QB h0);apply h0;have e:u*(α*ω)*α*w=u*α*(g*(u*α*w)):=by rw[hg];simp only[QA]
 rw[e,h,mul_zero,mul_zero]
theorem TN (H:YI R V){b w e:S}(he:¬R.N e)(h1:e*α=α)(hb:e*b=b) :
  α*ω*α*w*b=0:=by
 by_contra h0;have h2:α*w≠0:=by
  have:=QB h0;rw[QA]at this;exact QC this
 have h3:α*w*b≠0:=by
  have:α*ω*(α*w*b)≠0:=by simpa only[QA]using h0
  exact QC this
 have h4:=D.NC he h1 h2 (YV R he h3 hb);subst h4;apply h0;rw[QA (α*w),D.Z9 H,zero_mul]
theorem UL (H:YI R V){u w θ e:S}(he:¬R.N e)(hθ:R.N θ)(h1:e*θ=θ)(h2:θ*e=θ)
  (h:u*w=α*γ)(h5:u*θ*w≠0):u*θ*w=α*ω*(α*γ):=by
 have h0:u*w≠0:=h▸D.JH;rcases UK H he hθ h1 h2 h0 h5 with⟨c,k,hc,hk,k1,k2,h3,h4⟩|⟨c,k,hc,hk,k1,k2,h3,h4⟩
 ·rw[h4,h,D.r1 c k hc (YX R hc D.JH (h▸h3)) (QB (h4▸h5)) hk k1 k2]
 ·rw[h4,h,D.t1 c k hc (Y6 R hc D.JH (h▸h3)) (QC (h4▸h5)) hk k1 k2,D.LE]
end JG
theorem U0 (H:YI R V)(hW:KM R V){θ e a u v ρ σ:S}(he:¬R.N e)(hθ:R.N θ)(h1:e*θ=θ)
  (h2:θ*e=θ)(ha:R.Q9 a)(hu:R.N u)(hρ:R.N ρ)(hσ:R.N σ)(h:u*a*v=ρ*σ)
  (h0:ρ*σ≠0)(h5:u*θ*a*v≠0)(hl:¬R.YD (u,a*v) (ρ,σ)) :
  (∃c u0 c' g' ω η,u=c*u0∧JG R c (u0*(a*v)) c' g' ω η∧θ=a*(v*(η*u0))) ∨
  (∃c' g' ω η,JG R c' g' u a ω η∧¬R.N v∧θ*a=a*(η*g')):=by
 rw[QA]at h;rw[QA]at h5;have h0':u*(a*v)≠0:=h▸h0;have nav:R.N (a*v):=JB R ha.1 (QC h0');obtain⟨nd,hV⟩:=Z8 H he hθ h1 h2 h0' h5;obtain⟨c,u0,hc,rfl,l1⟩:=KG H hu (QB h0');obtain⟨c',ρ0,hc',rfl,l2⟩:=KG H hρ (QB h0);obtain⟨n1,l1⟩:=l1 _ nav h0';obtain⟨n2,l2⟩:=l2 _ hσ h0;have e1:c*u0*(a*v)=c*(u0*(a*v)):=QA _ _ _;have e2:c*(u0*(a*v))=c'*(ρ0*σ):=by rw[←e1,h,QA]
 rw[e1]at nd hV;obtain⟨ω,η,D|D⟩:=hW c _ c' _ hc hc' n1 n2 e2 hV
  (fun h=>hl (l1.trans _ _ _ (h.trans _ _ _ l2.symm))) nd
 ·refine Or.inl ⟨c,u0,c',_,ω,η,rfl,D,?_⟩;have h6:=D.UL H he hθ h1 h2 e1 h5;have h7:c*u0*θ=c*ω*(c*u0):=R.YE (c:=a*v) (by rw[h6];simp only[QA]) h5
  have h8:=QB h5;have h9:u0*θ=ω*c*u0:=R.YH (a:=c) (by simpa only[QA]using h7)
   (by rwa [←QA])
  refine R.YH (a:=u0) ?_ (QC (a:=c) (by rwa [←QA]))
  rw[h9,D.sq];simp only[QA]
 ·have hu0:¬R.N u0:=fun h=>D.aδ.2 _ _ h nav rfl;have h3:c*u0=c:=R.mul_id hu0 (QB h0');have h4:u0*(a*v)=a*v:=R.id_mul hu0 (QC (a:=c) (e1▸h0'));rw[h4]at D e2;have hv:¬R.N v:=fun h=>D.aδ.2 _ _ ha.1 h rfl;have h6:a*v=a:=R.mul_id hv (QC h0');rw[h6]at D e2;rw[h3,h6]at h5 ⊢;refine Or.inr ⟨c',_,ω,η,D,hv,?_⟩;have h7:=D.UL H he hθ h1 h2 e2 h5;refine R.YH (a:=c) ?_ (by rwa [←QA])
  rw[←QA,h7,D.LE,←e2,QA]
theorem JG.UM {α γ β δ ω η:S}(D:JG R α γ β δ ω η)(hG:Good R V)(hW:KM R V){u v ρ σ:S}
  (hu:R.N u)(hρ:R.N ρ)(hσ:R.N σ)(h:u*α*v=ρ*σ)
  (h0:ρ*σ≠0)(h5:u*(α*ω)*α*v≠0)(hl:¬R.YD (u,α*v) (ρ,σ)):False:=by
 have H:=hG.base;obtain⟨e,he,h1,h2⟩:=D.PR;have h1':e*(α*ω)=α*ω:=by rw[←QA,h1]
 have hu1:V (u*α):=by
  have h6:u*α*(ω*α*v)≠0:=by simpa only[QA]using h5
  refine H.YL (JB R (JB R D.nω (H.V0 _ (D.L7 H))) (QC h6)) h6
 have hu2:V (u*β):=by
  have h6:u*β*(δ*η*v)≠0:=by
   have e1:u*β*(δ*η*v)=u*(α*ω)*α*v:=by
    have:α*(ω*(α*v))=β*(δ*(η*v)):=by rw[←QA ω,D.sq,←QA β,←D.eq];simp only[QA]
    simp only[QA,this]
   rwa [e1]
  refine H.YL (JB R (JB R D.aδ.1 ?_) (QC h6)) h6
  have:=QC h6
  exact QB this
 rcases U0 H hW he D.LG h1' h2 D.aα hu hρ hσ h h0 h5 hl with
  ⟨c,u0,c',g',ω',η',rfl,D',h3⟩|⟨c',g',ω',η',D',hv,h3⟩
 ·have h4:ω=v*(η'*u0):=R.YH h3 D.PQ;have k1:=D.L7 H;have k2:=D.TM H;rw[h4,QA]at k1 k2;exact hG.ex.D5iii α β u0 c η' hu1 hu2 (H.V_r k1) (H.V_r k2) (D.NH H) (D.PM H) D'.T3 (D'.T4 H)
 ·obtain⟨g,hg⟩:=D.s_W hG (QB h5);have k0:α*(η'*g')≠0:=h3▸D.NG;have h4:ω*α=η'*g':=R.YH (by rw[←QA];exact h3) (by rw[←QA];exact D.NG)
  have h6:η'=g*c':=by
   refine R.YE (c:=g') ?_ (QC k0);rw[←h4,hg,QA,QA,D'.eq]
  refine hG.ex.D5iii u c' g α g' ?_ ?_ ?_ ?_ (D'.PM H) (D'.NH H) (D'.ZH H) (D'.ZG H)
  ·rw[QA,←hg];exact H.V_l (D.L6 H)
  ·rw[QA,←h6]
   have:=D.L6 H;rw[h3,←QA]at this;exact H.V_l this
  ·have h7:g'*g*u*α≠0:=by
    have e1:g'*g*u*α=ω'*(c'*g'):=by rw[QA g',←hg,QA g',h4,←QA,←D'.sq,QA]
    rw[e1]
    have:=D'.ne;rw[QA,QA]at this;exact QC this
   exact H.YL D.aα.1 h7
  ·rw[QA,←h6,←D'.sq];exact D'.L7 H
theorem ZI (H:YI R V){T:S→ Prop}{θ e u w t:S}(he:¬R.N e)(hθ:R.N θ)(h1:e*θ=θ)
  (h2:θ*e=θ)(h:u*w≠0)(h0:u*θ*w≠0)(ht:Sh T θ (u*w) t):t=u*θ*w:=by
 obtain⟨hs,u',a,v,-,e1,rfl⟩:=ht;rw[QA]at e1 hs ⊢;exact(T1 H he hθ h1 h2 e1 h h0 hs).symm
theorem ZJ (hG:Good R V)(hW:KM R V)(hZ:NA R V):T2 R V:=by
 intro z μ a c b d hz hzV hμ hcd hdm na nb nc nd h1 h2 hl;have H:=hG.base;have hμ0:μ≠0:=H.V0 _ hμ;have key:∃k,R.N k∧((z=k*μ∧∃e,¬R.N e∧e*k=k∧k*e=k∧e*μ=μ) ∨
   (z=μ*k∧∃e,¬R.N e∧e*k=k∧k*e=k∧μ*e=μ)):=by
  obtain⟨e,he,e1,e2⟩:=hcd;obtain⟨f,hf,f1,f2⟩:=hdm;rcases H.par hz hμ0 ⟨e,he,e1,e2⟩ ⟨f,hf,f1,f2⟩with⟨k,hk⟩|⟨k,hk⟩|⟨k,hk⟩|⟨k,hk⟩
  ·exfalso;by_cases nk:R.N k
   ·exact hμ0 (hk.trans (H.Vs z k hz hzV nk).1)
   ·rw[R.mul_id nk (hk▸hμ0)]at hk;exact hzV (hk▸hμ)
  ·have k0:μ*k≠0:=hk▸hz;refine⟨k,?_,Or.inr ⟨hk,f,hf,YR R hf k0 f2,Y6 R hf k0 (hk▸f1),f2⟩⟩;by_contra nk;rw[R.mul_id nk k0]at hk;exact hzV (hk▸hμ)
  ·exfalso;by_cases nk:R.N k
   ·exact hμ0 (hk.trans (H.Vs z k hz hzV nk).2)
   ·rw[R.id_mul nk (hk▸hμ0)]at hk;exact hzV (hk▸hμ)
  ·have k0:k*μ≠0:=hk▸hz;refine⟨k,?_,Or.inl ⟨hk,e,he,YX R he k0 (hk▸e1),YV R he k0 e2,e2⟩⟩;by_contra nk;rw[R.id_mul nk k0]at hk;exact hzV (hk▸hμ)
 have hnd:KF R μ:=by
  obtain⟨k,nk,⟨h3,e,he,k1,k2,-⟩|⟨h3,e,he,k1,k2,-⟩⟩:=key
  ·exact⟨e,k,he,nk,k1,k2,Or.inl (h3▸hz)⟩
  ·exact⟨e,k,he,nk,k1,k2,Or.inr (h3▸hz)⟩
 have h1':a*c≠0:=h1▸hμ0;have h2':b*d≠0:=h2▸hμ0;obtain⟨α,a0,aα,ea,l1⟩:=KG H na (QB h1');obtain⟨β,b0,aβ,eb,l2⟩:=KG H nb (QB h2');obtain⟨n1,l1⟩:=l1 c nc h1';obtain⟨n2,l2⟩:=l2 d nd h2';have hl':¬R.YD (α,a0*c) (β,b0*d):=fun h=>hl (l1.trans _ _ _ (h.trans _ _ _ l2.symm));have g1:α*(a0*c)=μ:=by rw[←QA,←ea,h1]
 have g2:β*(b0*d)=μ:=by rw[←QA,←eb,h2]
 have hne:∀α γ β δ ω η,JG R α γ β δ ω η→ α*γ=μ→ ∀e,¬R.N e→ e*μ=μ→ μ*e≠μ:=by
  intro α γ β δ ω η D h3 e he h4 h5;have h6:e*α=α:=YX R he D.JH (by rw[h3,h4])
  exact D.ωγ (D.NC he h6 D.JH (by rw[h3,h5])▸LD.rfl' R (QC D.JH))
 have hne':∀e,¬R.N e→ e*μ=μ→ μ*e≠μ:=by
  obtain⟨ω,η,D|D⟩:=hW α _ β _ aα aβ n1 n2 (g1.trans g2.symm) (g1▸hμ) hl' (g1▸hnd)
  ·exact hne _ _ _ _ _ _ D g1
  ·exact hne _ _ _ _ _ _ D g2
 have hHZ:HZ R V μ:=by
  intro z' h3 h4;obtain rfl:=H.Vz z' z h3 hz h4 hzV;refine⟨?_,fun _=>?_⟩
  ·rintro⟨e,f,he,hf,e1,e2,f1,f2⟩;obtain⟨e',he',e3,e4⟩:=hdm;refine hne' e he e1 ?_;have h5:e'*e≠0:=QC (a:=z') (by rw[←QA,e3,e2];exact h3)
   have h6:e'=e:=by rw[←R.mul_id he h5,R.id_mul he' h5]
   rw[←h6,e4]
  ·obtain⟨e',he',e3,e4⟩:=hdm;exact⟨e',he',e4,e3⟩
 have main:∀α γ β δ ω η,Dia R α γ β δ ω η→ α*γ=μ→ β*δ=μ→ ∃α γ β δ T θ,R.N α∧R.N γ∧R.N β ∧R.N δ∧α*γ=μ∧β*δ=μ∧YW R z T θ β δ ∧∀p q,R.N p→ R.N q→ p*q=μ→ R.YD (p,q) (α,γ)∨(p=β∧q=δ):=by
  intro α γ β δ ω η D' m1 m2;have D:JG R α γ β δ ω η:=⟨D'.aα,D'.aβ,D'.aδ,D'.nγ,D'.nω,D'.nη,D'.eq,D'.sq,D'.ne,D'.r1,D'.t1,D'.ωγ,D'.γω,D'.βr,D'.δt,D'.uniq⟩;obtain⟨e,he,e1,e2⟩:=D.PR;have e3:e*(α*ω)=α*ω:=by rw[←QA,e1]
  have hzr:z=α*ω*μ:=by
   obtain⟨k,nk,⟨h3,f,hf,k1,k2,k3⟩|⟨h3,f,hf,k1,k2,k3⟩⟩:=key
   ·rw[h3,D.r1 f k hf (YX R hf D.JH (by rw[m1,k3])) (QB (h3▸hz)) nk k1 k2]
   ·rw[h3,D.t1 f k hf (Y6 R hf D.JH (by rw[m1,k3])) (QC (h3▸hz)) nk k1 k2,←m1,D.LE]
  have nβα:β≠α:=D.NM.symm;have hsz:∀t,Sh (fun a=>a=α) (α*ω) μ t→ t=z:=fun t ht=>by
   have e4:e*μ=μ:=by rw[←m1,←QA,e1]
   have e5:e*(α*ω)*μ≠0:=by rw[e3,←hzr];exact hz
   have e6:e*μ≠0:=by rw[e4];exact hμ0
   have e7:Sh (fun a=>a=α) (α*ω) (e*μ) t:=by rw[e4];exact ht
   rw[ZI H he D.LG e3 e2 e6 e5 e7,e3,hzr]
  have hSα:∀q σ,α*ω*(α*q)*σ≠0→ Sh (fun a=>a=α) (α*ω) (α*q) (α*ω*(α*q)):=fun q σ h=>by
   refine⟨QB h,e,α,q,rfl,by rw[e1],?_⟩
   simp only[e3,QA]
  refine⟨α,γ,β,δ,fun a=>a=α,α*ω,D.aα.1,D.nγ,D.aβ.1,D.aδ.1,m1,m2,?_,?_⟩
  ·refine TL H he D.LG e3 e2 ?_ ?_ ?_ ?_ D.aβ ?_ ?_ ?_
   ·rintro a rfl;exact⟨D.aα,e1⟩
   ·rintro a b w rfl rfl;exact D.TN H he e1 e1
   ·rintro u a w rfl hu h3 h4;exact(D.T5 hG h3 h4).elim
   ·intro _ t a ht ha;rw[m2]at ht;rw[hsz t ht];exact(H.Vs z a hz hzV ha).symm
   ·rintro a v ρ σ rfl hρ hσ h3 h4 h5;obtain⟨c,q,hc,rfl,-⟩:=KG H hρ (QB h4);have h6:a*ω*(c*q)*σ≠0:=by rwa [QA (a*ω),←h3,←QA]
    rcases D'.into c hc (by rw[←QA]at h6;exact QB (QB h6))with rfl|rfl
    ·exact Or.inl (Or.inl ⟨_,hSα q σ h6,by rw[QA,←h3,←QA]⟩)
    ·obtain⟨k,rfl,hk⟩:=D.uniq v (q*σ) (by rw[h3,QA]) (h3▸h4)
     have nk:¬R.N k:=fun nk=>h5 (by
      have:a*ω*a*(γ*k)=a*ω*(a*γ)*k:=by simp only[QA]
      rw[this,m1,←hzr,(H.Vs z k hz hzV nk).1])
     have h7:c*(q*σ)≠0:=by rwa [←QA]
     rw[R.mul_id nk (hk▸QC h7)]at hk;have nq:¬R.N q:=fun nq=>D.aδ.2 _ _ nq hσ hk.symm;refine Or.inr ⟨R.mul_id nq (QB h4),?_⟩;rw[←hk,R.id_mul nq (QC h7)]
   ·rintro u a v ρ σ hu rfl hρ hσ h3 h4 h5 h6;exact D.UM hG hW hu hρ hσ h3 h4 h5 h6
   ·refine Or.inl ⟨by rwa [m2],?_,?_,?_⟩
    ·rw[m2];refine⟨hz,e,α,γ,rfl,by rw[e1,m1],?_⟩
     rw[e3,QA,m1,hzr]
    ·intro t ht;exact absurd (ht.arrow D.aβ (QB (m2.symm▸hμ0:β*δ≠0)) (by rintro a rfl;exact D.aα)) nβα
    ·intro t ht;have h7:δ=α:=Sh.arrow (T:=fun a=>a=α) D.aδ (QC (m2.symm▸hμ0:β*δ≠0))
      (fun a (ha:a=α)=>ha▸D.aα) ht
     exfalso;subst h7;have h8:β*δ≠0:=m2.symm▸hμ0;have h9:e*β=β:=YX R he h8 (by rw[m2,←m1,←QA,e1])
     exact H.noloop β D.aβ e he h9 (YV R he h8 e1)
  ·intro p q np nq h3;have h4:p*q≠0:=h3▸hμ0;obtain⟨c,p0,hc,rfl,l⟩:=KG H np (QB h4);obtain⟨n3,l⟩:=l q nq h4;have h5:α*ω*c*(p0*q)≠0:=by
    have:α*ω*c*(p0*q)=α*ω*(c*p0*q):=by simp only[QA]
    rw[this,h3,←hzr];exact hz
   have h6:c*(p0*q)≠0:=by rwa [←QA]
   rcases D'.into c hc (QB h5)with rfl|rfl
   ·have h7:p0*q=γ:=R.YH (by rw[←QA,h3,m1]) h6
    rw[h7]at l;exact Or.inl l
   ·have h7:p0*q=δ:=R.YH (by rw[←QA,h3,m2]) h6
    have np0:¬R.N p0:=fun h=>D.aδ.2 _ _ h nq h7.symm;exact Or.inr ⟨R.mul_id np0 (QB h4),by rw[←h7,R.id_mul np0 (QC h6)]⟩
 obtain⟨ω,η,D|D⟩:=hZ α _ β _ aα aβ n1 n2 (g1.trans g2.symm) (g1▸hμ) hl' (g1▸hnd) (g1▸hHZ)
 ·exact main _ _ _ _ _ _ D g1 g2
 ·exact main _ _ _ _ _ _ D g2 g1
end HelperS2
end Ray
namespace Ray
section HelperS3
variable {S:Type} [SemigroupWithZero S]{R:Ray S}{V:S→ Prop}
theorem N8 (hG:Good R V){a b θ c d:S}(h1:V (a*θ))(h2:V (b*θ))(h3:V c)(h4:V d)
  (h5:R.Dmn θ c)(h6:R.Dmn θ d)(h7:¬RD a b)(h8:¬RD b a)(h9:¬RD c (a*θ))(h10:¬RD c (b*θ))
  (h11:¬RD d (a*θ))(h12:¬RD d (b*θ))(h13:¬RD c d)(h14:¬RD d c)(h15:¬RD θ c)
  (h16:¬RD θ d):False :=hG.exop.D5i (QX a) (QX b) (QX θ) (QX c) (QX d)
  h1 h2 h3 h4 (Y5.2 h5) (Y5.2 h6) (fun h=>h7 (YS.1 h)) (fun h=>h8 (YS.1 h))
  (fun h=>h9 (YS.1 h)) (fun h=>h10 (YS.1 h)) (fun h=>h11 (YS.1 h)) (fun h=>h12 (YS.1 h))
  (fun h=>h13 (YS.1 h)) (fun h=>h14 (YS.1 h)) (fun h=>h15 (YS.1 h)) (fun h=>h16 (YS.1 h))
theorem ZK (H:YI R V){e:S}(he:¬R.N e):∀(u:S),u≠0→ u*e=u → ∃g κ,u=g*κ∧g*e=g∧e*κ=κ∧κ*e=κ∧∀k l,R.N l→ e*l=l→ l*e=l→ g≠k*l:=by
 obtain⟨d,D,-,hd⟩:=H.len
 suffices hh:∀(n:ℕ) (u:S),d u≤ n→ u≠0→ u*e=u → ∃g κ,u=g*κ∧g*e=g∧e*κ=κ∧κ*e=κ∧∀k l,R.N l→ e*l=l→ l*e=l→ g≠k*l from
  fun u=>hh _ u le_rfl
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  intro u hn h0 h1;have he0:e≠0:=QC (a:=u) (by rwa [h1])
  have hee:e*e=e:=by
   obtain⟨f,hf,h2⟩:=R.Y3 he0;have h3:=R.id_mul he (b:=f) (by rwa [h2])
   rw[h2]at h3;rw[←h3]at h2;exact h2
  by_cases hc:∃k l,R.N l∧e*l=l∧l*e=l∧u=k*l
  ·obtain⟨k,l,hl,l1,l2,rfl⟩:=hc;by_cases hk:R.N k
   ·obtain⟨g,κ,h2,h3,h4,h5,h6⟩:=ih (d k) (lt_of_lt_of_le (hd k l hk hl h0).1 hn) k le_rfl
     (QB h0) (YV R he h0 l1)
    exact⟨g,κ*l,by rw[h2,QA],h3,by rw[←QA,h4],by rw[QA,l2],h6⟩
   ·refine⟨e,l,by rw[l1,R.id_mul hk h0],hee,l1,l2,fun k' l' hl' _ _ h7=>he ?_⟩
    rw[h7];exact J5 R hl' (h7▸he0)
  ·exact⟨u,e,h1.symm,h1,hee,hee,fun k l hl h2 h3 h4=>hc ⟨k,l,hl,h2,h3,h4⟩⟩
theorem XP (hG:Good R V){z β α τ e:S}(hz:z≠0)(hzV:¬V z)(aβ:R.Q9 β)(aα:R.Q9 α)
  (nτ:R.N τ)(h0:β*α=0)(h1:β*τ*α=z)(he:¬R.N e)(eβ:β*e=β)(eα:e*α=α)
  (hE:∀w,α*w*e=α*w→ α*w≠0→ τ*(α*w)=0){u w:S}(hu:R.N u)(h2:u*α*w=0)
  (h3:u*τ*α*w≠0):u=β∧¬R.N w:=by
 have H:=hG.base;have z1:β*τ*α≠0:=h1▸hz;have βτ0:β*τ≠0:=QB z1;have τα0:τ*α≠0:=QC (a:=β) (by rwa [←QA])
 have τ1:e*τ=τ:=YR R he βτ0 eβ;have τ2:τ*e=τ:=YV R he τα0 eα;have τ0:τ≠0:=QC βτ0;have β0:β≠0:=QB βτ0;have α0:α≠0:=QC τα0;have ee:¬R.N e:=he;have uτ0:u*τ≠0:=QB (QB h3);have uτα0:u*τ*α≠0:=QB h3;have u0:u≠0:=QB uτ0;have ue:u*e=u:=YV R he uτ0 τ1;have Vβ:V β:=H.YL nτ βτ0;have Vβτ:V (β*τ):=H.YL aα.1 z1;have Vτα:V (τ*α):=H.YQ aβ.1 (by rwa [←QA])
 have αl:∀l,R.N l→ l*e=l→ ¬LD l α:=fun l hl l2 h=>by
  have:=aα.ld α0 hl h
  exact H.noloop α aα e he eα (by rw[this,l2])
 have βl:∀l,R.N l→ e*l=l→ ¬RD l β:=fun l hl l1 h=>by
  have:=aβ.rd β0 hl h
  exact H.noloop β aβ e he (by rw[this,l1]) eβ
 have dl:∀{g:S},g*e=g→ ∀{l:S},l*e=l→ R.Dmn l g:=fun hg l hl=>⟨e,he,hl,hg⟩;have zl:∀x y,x*z*y≠0→ ¬R.N x∧¬R.N y:=fun x y h=>by
  refine⟨fun hx=>h ?_,fun hy=>h ?_⟩
  ·rw[(H.Vs z x hz hzV hx).2,zero_mul]
  ·rw[QA,(H.Vs z y hz hzV hy).1,mul_zero]
 have nββτ:¬RD β (β*τ):=by
  rintro⟨k,hk⟩;exact z1 (by rw[hk,QA,h0,mul_zero])
 have nατα:¬LD α (τ*α):=by
  rintro⟨k,hk⟩;exact z1 (by rw[QA,hk,←QA,h0,zero_mul])
 have F1:∀l,u*τ≠l*u:=fun l h=>h3 (by
  have:u*τ*α*w=l*(u*α*w):=by rw[h];simp only[QA]
  rw[this,h2,mul_zero])
 obtain⟨g,κ,rfl,ge,κ1,κ2,hmin⟩:=ZK H he u u0 ue;have g0:g≠0:=QB u0;have κ0:κ≠0:=QC u0;have hc:κ*τ=τ*κ:=LO H he κ1 κ2 τ1 τ2;have ngτ:¬RD τ g:=fun⟨k,hk⟩=>hmin k τ nτ τ1 τ2 hk;have hs:g*τ*(κ*α*w)≠0:=by
  have e1:g*τ*(κ*α*w)=g*κ*τ*α*w:=by rw[QA g κ,hc];simp only[QA]
  rwa [e1]
 have F2:∀l,g*τ≠l*g:=fun l h=>F1 l (by rw[QA,hc,←QA,h,QA])
 have ng:R.N g:=by
  by_contra ng;have h4:g*κ=κ:=R.id_mul ng u0;have h5:e*κ=κ*e:=by rw[κ1,κ2]
  refine F1 τ ?_;rw[h4,hc]
 have gτ0:g*τ≠0:=QB hs;have Vg:V g:=H.YL nτ gτ0;have nz:∀x:S,x*α≠0→ ¬V (x*α)→ x=β*τ:=fun x hx hv =>
  R.YE (c:=α) ((H.Vz _ _ hx hz hv hzV).trans h1.symm) hx
 have hτw:∀x k:S,x*τ=k*β→ x*τ*α=0:=fun x k h=>by rw[h,QA,h0,mul_zero]
 by_cases nκ:R.N κ
 ·exfalso;have F3:β*(κ*(τ*α))=0:=by
   by_contra b0;have b1:β*(τ*α)≠0:=by rwa [←QA]
   have b2:β*(τ*α)=z:=by rw[←QA,h1]
   have b3:β*(κ*(τ*α))≠β*(τ*α):=fun h =>
    H.TY (R.YH h b0).symm τα0 nκ
   obtain⟨c,hc1,c1⟩:=R.Y9 β0;obtain⟨f,hf,f1⟩:=R.Y3 α0;rcases H.par b0 b1 ⟨c,hc1,by rw[←QA,c1],by rw[←QA,c1]⟩
    ⟨f,hf,by simp only[QA,f1],by simp only[QA,f1]⟩with⟨l,hl⟩|⟨l,hl⟩|⟨l,hl⟩|⟨l,hl⟩
   ·exact H.nil' (x:=τ*α) (g:=κ) (l:=l) (R.YH (a:=β) (by rw[hl];simp only[QA]) b1)
     τα0 (Or.inl nκ)
   ·by_cases nl:R.N l
    ·exact b0 (by rw[hl,b2,(H.Vs z l hz hzV nl).1])
    ·exact b3 (by rw[hl,R.mul_id nl (hl▸b0)])
   ·refine H.nil' (x:=β*τ) (g:=l) (l:=κ) (R.YE (c:=α) ?_ z1) βτ0 (Or.inr nκ)
    have:l*(β*τ)*κ*α=l*(β*(τ*κ*α)):=by simp only[QA]
    rw[this,←hc,QA β,hl,QA κ]
   ·by_cases nl:R.N l
    ·exact b0 (by rw[hl,b2,(H.Vs z l hz hzV nl).2])
    ·exact b3 (by rw[hl,R.id_mul nl (hl▸b0)])
  have nβg:¬RD β g:=by
   rintro⟨k,rfl⟩;apply h3
   have:k*β*κ*τ*α*w=k*(β*(κ*(τ*α)))*w:=by simp only[QA]
   rw[this,F3,mul_zero,zero_mul]
  have ngβ:¬RD g β:=fun h=>nβg (aβ.rd β0 ng h▸RD.rfl' R β0);have nκg:¬RD κ g:=fun⟨k,hk⟩=>hmin k κ nκ κ1 κ2 hk;have Vu:V (g*κ):=H.YL nτ uτ0;by_cases gα:g*α=0
  ·have ngβx:∀x:S,β*x*α≠0→ ¬RD g (β*x):=by
    rintro x hx ⟨k,hk⟩;exact hx (by rw[hk,QA,gα,mul_zero])
   by_cases hb:RD β (g*τ)
   ·obtain⟨k,hk⟩:=hb;have βκα:β*κ*α≠0:=by
     have:g*τ*(κ*α*w)=k*(β*κ*α)*w:=by rw[hk];simp only[QA]
     rw[this]at hs;exact QC (QB hs)
    refine N8 hG Vu (H.YL aα.1 βκα) Vg Vβ (dl ge κ2) (dl eβ κ2) ngβ nβg ?_ (ngβx κ βκα) ?_ ?_ ngβ nβg
     nκg (βl κ nκ κ1)
    ·rintro⟨l,hl⟩;apply uτα0;rw[hl,QA l,QA l,hτw g k hk,mul_zero]
    ·rintro⟨l,hl⟩;have e1:l*z*w≠0:=by
      have:g*κ*τ*α*w=l*z*w:=by rw[hl,←h1];simp only[QA]
      rwa [←this]
     have e2:g*κ=β:=by rw[hl,R.id_mul (zl _ _ e1).1 (hl▸u0)]
     exact aβ.2 g κ ng nκ e2.symm
    ·rintro⟨l,hl⟩;exact βκα (by rw[hl,QA,h0,mul_zero])
   ·have e1:g*τ*κ≠0:=by
     have:g*τ*(κ*α*w)=g*τ*κ*α*w:=by simp only[QA]
     rw[this]at hs;exact QB (QB hs)
    exact N8 hG (H.YL nκ e1) Vβτ Vg Vβ (dl ge τ2) (dl eβ τ2) ngβ nβg
     (fun⟨l,hl⟩=>F2 l hl) (ngβx τ z1) hb nββτ ngβ nβg ngτ (βl τ nτ τ1)
  ·have e1:g*τ*(κ*α*w)=g*(τ*κ*α)*w:=by simp only[QA]
   rw[e1]at hs;have hs1:=QC (QB hs);refine hG.ex.D22 α κ g τ ?_ Vu Vτα (H.YL aα.1 hs1) ?_ (αl κ nκ κ2) ?_ ngτ
   ·by_contra hv;exact ngτ ⟨β,nz g gα hv⟩
   ·rintro⟨x,rfl⟩;exact QB hs1 (hE x κ2 κ0)
   ·rintro⟨k,hk⟩;exact F2 (g*k) (by rw[QA,←hk])
 ·have e1:g*κ=g:=R.mul_id nκ u0;rw[e1]at h2 h3 uτα0 ⊢;by_cases gα:g*α=0
  ·by_cases hg:g=β
   ·refine⟨hg,fun nw=>h3 ?_⟩;rw[hg,h1,(H.Vs z w hz hzV nw).1]
   ·exfalso;have ngβ:¬RD g β:=fun h=>hg (aβ.rd β0 ng h).symm;have nβg:¬RD β g:=by
     rintro⟨k,hk⟩;have e2:k*z*w≠0:=by
      have:g*τ*α*w=k*z*w:=by rw[hk,←h1];simp only[QA]
      rwa [←this]
     exact hg (by rw[hk,R.id_mul (zl _ _ e2).1 (hk▸g0)])
    refine N8 hG (H.YL aα.1 uτα0) Vβτ Vg Vβ (dl ge τ2) (dl eβ τ2) ngβ nβg
     (fun⟨l,hl⟩=>F2 l hl) ?_ ?_ nββτ ngβ nβg ngτ (βl τ nτ τ1)
    ·rintro⟨k,hk⟩;exact z1 (by rw[hk,QA,gα,mul_zero])
    ·rintro⟨k,hk⟩;exact uτα0 (hτw g k hk)
  ·exfalso;have Vgα:V (g*α):=by
    by_contra hv;exact ngτ ⟨β,nz g gα hv⟩
   refine hG.ex.D5ii α g τ α g aα.1 ng Vgα ?_ Vgα (fun⟨l,hl⟩=>F2 l hl) ngτ nατα (αl τ nτ τ2);by_contra hv;have e2:g=β:=R.YE (nz _ uτα0 hv) gτ0;exact gα (by rw[e2,h0])
theorem ZL (H:YI R V){α τ e:S}(aα:R.Q9 α)(nτ:R.N τ)(he:¬R.N e)(τ1:e*τ=τ)
  (τ2:τ*e=τ)
  (hS:∀c p d,R.Q9 p→ R.N c→ R.N d→ α*c=p*d→ V (α*c)→ KF R (α*c) → R.YD (α,c) (p,d)) :
  ∀c p d,R.Q9 p→ R.N c→ R.N d→ α*c=p*d→ τ*(α*c)≠0→ p=α:=by
 obtain⟨len,D,-,hd⟩:=H.len
 suffices hh:∀(n:ℕ) c p d,len (α*c)≤ n→ R.Q9 p→ R.N c→ R.N d→ α*c=p*d → τ*(α*c)≠0→ p=α from fun c p d=>hh _ c p d le_rfl
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  intro c p d hn ap nc nd h h0;have h1:α*c≠0:=QC h0;have hl:=hS c p d ap nc nd h (H.YQ nτ h0) ⟨e,τ,he,nτ,τ1,τ2,Or.inl h0⟩;have key:∀x y:S × S,R.YD x y→ x.1*x.2=y.1*y.2 ∧(x.1*x.2=α*c→ (LD α x.1↔LD α y.1)):=by
   intro x y hxy
   induction hxy with
   | rel x y h =>
    obtain⟨a,b,c',ha,hb,hc,rfl,rfl⟩:=h;refine⟨(QA _ _ _).symm,fun h2=>⟨fun h3=>h3.mr b,?_⟩⟩;rintro⟨k,hk⟩;simp only at h2 hk ⊢;rw[←QA]at h2;have h3:a*b*c'≠0:=h2▸h1;have hab:=QB h3;have h4:=(hd (a*b) c' (R.N_mul ha hb hab) hc h3).1;obtain⟨s,a0,as,ea,hs⟩:=KG H ha (QB hab);have h5:α*k=s*(a0*b):=by rw[←hk,ea,QA]
    have nk:R.N k:=by
     by_contra nk;rw[R.mul_id nk (hk▸hab)]at hk;exact aα.2 a b ha hb hk.symm
    have h6:τ*(α*k)≠0:=by
     rw[←h2,←QA,hk]at h0;exact QB h0
    have h7:=ih (len (α*k)) (by rw[←hk];rw[h2]at h4;omega) k s (a0*b) le_rfl as nk (hs b hb hab).1 h5 h6
    rw[ea,h7];exact LD.self _ _
   | refl x=>exact⟨rfl,fun _=>Iff.rfl⟩
   | symm x y _ ih=>exact⟨ih.1.symm,fun h=>(ih.2 (ih.1.trans h)).symm⟩
   | trans x y w _ _ ih1 ih2 =>
    exact⟨ih1.1.trans ih2.1,fun h=>(ih1.2 h).trans (ih2.2 (ih1.1.symm.trans h))⟩
  exact ap.ld (QB (h▸h1)) aα.1
   (((key _ _ hl).2 rfl).1 (LD.rfl' R (QB h1)))
def T1' (R:Ray S)(V:S→ Prop):Prop:=∀z β α τ,z≠0→ ¬V z→ R.Q9 β→ R.Q9 α→ R.N τ → (∃e,¬R.N e∧β*e=β∧e*α=α)→ β*α=0→ β*τ*α=z→ ∃T θ,YW R z T θ β α
theorem ZM (hG:Good R V)(hW:KM R V)(hZ:NA R V):T1' R V:=by
 rintro z β α τ hz hzV aβ aα nτ ⟨e,he,eβ,eα⟩ h0 h1;have H:=hG.base;have z1:β*τ*α≠0:=h1▸hz;have βτ0:β*τ≠0:=QB z1;have τα0:τ*α≠0:=QC (a:=β) (by rwa [←QA])
 have τ1:e*τ=τ:=YR R he βτ0 eβ;have τ2:τ*e=τ:=YV R he τα0 eα;have τ0:τ≠0:=QC βτ0;have β0:β≠0:=QB βτ0;have α0:α≠0:=QC τα0;have nατα:¬LD α (τ*α):=by
  rintro⟨k,hk⟩;exact z1 (by rw[QA,hk,←QA,h0,zero_mul])
 have nατ:¬LD α τ:=fun h=>nατα (h.mr α);have hids:∀x f,x≠0→ ¬R.N f→ e*x=x→ f*x=x→ f=e:=fun x f hx hf h2 h3=>by
  have h4:f*e≠0:=QB (b:=x) (by rw[QA,h2,h3];exact hx)
  rw[←R.mul_id he h4,R.id_mul hf h4]
 have hHZ:∀μ,μ≠0→ e*μ=μ→ HZ R V μ:=by
  intro μ hμ h2 z' h3 h4;obtain rfl:=H.Vz z' z h3 hz h4 hzV;constructor
  ·rintro⟨f,g,hf,-,f1,f2,-,-⟩;rw[hids μ f hμ hf h2 f1,←h1]at f2;exact H.noloop α aα e he eα (Y6 R he z1 f2)
  ·rintro⟨f,hf,f1,f2⟩;rw[hids μ f hμ hf h2 f1,←h1,QA]at f2;exact(H.noloop β aβ e he (YX R he (by rwa [←QA]) f2) eβ).elim
 have hS:∀c p d,R.Q9 p→ R.N c→ R.N d→ α*c=p*d→ V (α*c)→ KF R (α*c) → ¬R.YD (α,c) (p,d)→ ∃ω η,Dia R p d α c ω η:=by
  intro c p d ap nc nd h hV hn hl;obtain⟨ω,η,D|D⟩:=hZ α c p d aα ap nc nd h hV hl hn (hHZ _ (H.V0 _ hV) (by rw[←QA,eα]))
  ·exact(nατ (D.r1 e τ he eα τ0 nτ τ1 τ2▸LD.self _ _)).elim
  ·exact⟨ω,η,D⟩
 have hαw:∀w,α*w≠0→ R.N (α*w):=fun w h=>JB R aα.1 h;have fin:∀T:S→ Prop,T α→ (∀a,T a→ R.Q9 a∧e*a=a) → (∀w,α*w*e=α*w→ α*w≠0→ τ*(α*w)=0) → (∀a b w,T a→ T b→ a≠α→ τ*a*w*b=0) → (∀u a w,T a→ a≠α→ R.N u→ u*a*w=0→ u*τ*a*w≠0→ False) → (∀a v c d,T a→ R.Q9 c→ R.N d→ a*v=c*d→ τ*(a*v)≠0→ T c) → (∀u a v ρ σ,R.N u→ T a→ a≠α→ R.N ρ→ R.N σ→ u*a*v=ρ*σ→ ρ*σ≠0→ u*τ*a*v≠0 → ¬R.YD (u,a*v) (ρ,σ)→ False)→ YW R z T τ β α:=by
  intro T Tα hT hE hE' hz' hid hess;refine TL H he nτ τ1 τ2 hT ?_ ?_ (fun h=>absurd h0 h) aβ ?_ ?_ ?_
  ·intro a b w ha hb;by_cases haα:a=α
   ·subst haα;by_contra h;have h2:τ*(a*w)*b≠0:=by rwa [←QA]
    have h3:a*w*b≠0:=QC (a:=τ) (by rwa [←QA])
    exact QB h2 (hE w (YV R he h3 (hT b hb).2) (QB h3))
   ·exact hE' a b w ha hb haα
  ·intro u a w ha hu h2 h3;by_cases haα:a=α
   ·subst haα
    have:=XP hG hz hzV aβ aα nτ h0 h1 he eβ eα hE hu h2 h3
    exact⟨this.1,rfl,this.2⟩
   ·exact(hz' u a w ha haα hu h2 h3).elim
  ·intro a v ρ σ ha hρ hσ h2 h3 h4;obtain⟨c,q,hc,rfl,-⟩:=KG H hρ (QB h3);have h5:a*v=c*(q*σ):=by rw[h2,QA]
   have h6:τ*(a*v)≠0:=by rwa [←QA]
   have Tc:=hid a v c (q*σ) ha hc (J5 R hσ (QC (h5▸QC h6))) h5 h6;have h7:τ*(c*q)*σ=τ*a*v:=by rw[QA,←h2,QA]
   refine Or.inl (Or.inl ⟨τ*(c*q),⟨QB (h7▸h4),e,c,q,Tc,?_,?_⟩,h7⟩)
   ·rw[(hT c Tc).2]
   ·rw[τ1,QA]
  ·intro u a v ρ σ hu ha hρ hσ h2 h3 h4 h5;by_cases haα:a=α
   ·subst haα;rcases U0 H hW he nτ τ1 τ2 aα hu hρ hσ h2 h3 h4 h5 with
     ⟨c,u0,c',g',ω,η,-,-,h6⟩|⟨c',g',ω,η,-,-,h6⟩
    ·exact nατ ⟨_,h6⟩
    ·exact nατα ⟨_,h6⟩
   ·exact hess u a v ρ σ hu ha haα hρ hσ h2 h3 h4 h5
  ·refine Or.inr ⟨h0,Or.inl ⟨⟨τ*α,?_,by rw[←QA,h1]⟩,?_⟩⟩
   ·obtain⟨f,hf,f1⟩:=R.Y3 α0;exact⟨τα0,e,α,f,Tα,by rw[eα,f1],by rw[τ1,QA,f1]⟩
   ·intro t ht;exact(H.noloop β aβ e he (hT β (ht.arrow aβ β0 (fun a ha=>(hT a ha).1))).2 eβ).elim
 by_cases hD3:∃α₃ γ₃ γ ω₃ η₃,Dia R α₃ γ₃ α γ ω₃ η₃
 ·obtain⟨α₃,γ₃,γ,ω₃,η₃,D'⟩:=hD3;have D:JG R α₃ γ₃ α γ ω₃ η₃:=⟨D'.aα,D'.aβ,D'.aδ,D'.nγ,D'.nω,D'.nη,D'.eq,D'.sq,D'.ne,D'.r1,D'.t1,D'.ωγ,D'.γω,D'.βr,D'.δt,D'.uniq⟩;have e3:e*α₃=α₃:=by
   have h2:α*γ≠0:=D.eq▸D.JH;exact YX R he D.JH (by rw[D.eq,←QA,eα])
  have hτ:τ=α₃*ω₃:=D.r1 e τ he e3 τ0 nτ τ1 τ2;refine⟨fun a=>a=α∨a=α₃,τ,fin _ (Or.inl rfl) ?_ ?_ ?_ ?_ ?_ ?_⟩
  ·rintro a (rfl|rfl)
   ·exact⟨aα,eα⟩
   ·exact⟨D.aα,e3⟩
  ·intro w h2 h3;exact(nατ ⟨w,by rw[hτ,←D.r1 e _ he e3 h3 (hαw w h3) (by rw[←QA,eα]) h2]⟩).elim
  ·rintro a b w (rfl|rfl) hb h
   ·exact absurd rfl h
   ·have eb:e*b=b:=by
     rcases hb with rfl|rfl
     ·exact eα
     ·exact e3
    rw[hτ];exact D.TN H he e3 eb
  ·rintro u a w (rfl|rfl) h hu h2 h3
   ·exact h rfl
   ·rw[hτ]at h3;exact D.T5 hG h2 h3
  ·intro a v c d _ hc hd h2 h3;rw[h2,hτ,←QA]at h3;exact(D'.into c hc (QB h3)).symm
  ·rintro u a v ρ σ hu (rfl|rfl) h hρ hσ h2 h3 h4 h5
   ·exact h rfl
   ·rw[hτ]at h4;exact D.UM hG hW hu hρ hσ h2 h3 h4 h5
 ·have hred:=ZL H aα nτ he τ1 τ2 (fun c p d ap nc nd h hV hn=>by
   by_contra hl;obtain⟨ω,η,D⟩:=hS c p d ap nc nd h hV hn hl;exact hD3 ⟨_,_,_,_,_,D⟩)
  refine⟨fun a=>a=α,τ,fin _ rfl ?_ ?_ ?_ ?_ ?_ ?_⟩
  ·rintro a rfl;exact⟨aα,eα⟩
  ·intro w h2 h3;by_contra h4;have nw:R.N w:=by
    by_contra nw;rw[R.mul_id nw h3]at h2;exact H.noloop α aα e he eα h2
   obtain⟨r,hr,r1,r2,h5⟩:=H.KR τ0 nτ he τ1 τ2;have hαr:LD α r:=by
    rcases hr.dvd he r1 h3 (hαw w h3) (by rw[←QA,eα]) h2 with h6|⟨⟨k,hk⟩,-⟩
    ·exact⟨w,h6.symm⟩
    ·have r0:r≠0:=QB (hk▸h3);obtain⟨c,q,hc,eq,-⟩:=KG H hr.1 r0;have nq:R.N q:=by
      by_contra nq;rw[R.mul_id nq (eq▸r0)]at eq;exact hr.LZ H (eq▸hc)
     have h7:α*w=c*(q*k):=by rw[hk,eq,QA]
     have h8:=hred w c (q*k) hc nw (JB R nq (QC (h7▸h3))) h7 h4;rw[eq,h8];exact LD.self _ _
   rcases h5 with rfl|⟨h5,-⟩
   ·exact nατ hαr
   ·exact nατ (hαr.trans h5)
  ·rintro a b w rfl - h;exact absurd rfl h
  ·rintro u a w rfl h;exact absurd rfl h
  ·rintro a v c d rfl hc hd h2 h3;refine hred v c d hc ?_ hd h2 h3;by_contra nv;rw[R.mul_id nv (QC h3)]at h2;exact aα.2 c d hc.1 hd h2
  ·rintro u a v ρ σ - rfl h;exact absurd rfl h
end HelperS3
end Ray
section Cleave
variable {K A:Type} [Field K][Ring A][Algebra K A]
def C_P {I J Ar:Type} [Fintype J](v:J→ I)(src tgt:Ar→ I)(s:Ar→ A)
  (C:Ar→ J→ J→ K)(j₀:J)(M:Type) [AddCommGroup M][Module A M][Module K M]:Prop :=∃(y:J→ M) (ψ:J→ M →ₗ[K] K),(∀e j,v j=src e→ s e•y j=∑ k,C e j k•y k) ∧(∀e j,v j=tgt e→ ∀z,ψ j (s e•z)=∑ k,C e k j*ψ k z)∧ψ j₀ (y j₀)≠0
variable {I J Ar:Type} [Fintype J]{v:J→ I}{src tgt:Ar→ I}{s:Ar→ A}
 {C:Ar→ J→ J→ K}{j₀:J}
theorem WT {M N:Type} [AddCommGroup M][Module A M][Module K M][IsScalarTower K A M]
  [AddCommGroup N][Module A N][Module K N][IsScalarTower K A N](f:M ≃ₗ[A] N)
  (h:C_P v src tgt s C j₀ M):C_P v src tgt s C j₀ N:=by
 obtain⟨y,ψ,h1,h2,h3⟩:=h;refine⟨fun j=>f (y j),fun j=>ψ j ∘ₗ (f.symm.toLinearMap.restrictScalars K),fun e j hj=>?_,fun e j hj z=>?_,?_⟩
 ·rw[←map_smul,h1 e j hj,map_sum];refine QT rfl fun k _=>?_;exact(f.toLinearMap.restrictScalars K).map_smul _ _
 ·have:=h2 e j hj (f.symm z)
  rw[←map_smul]at this;exact this
 ·simpa using h3
theorem WU {M:Type} [AddCommGroup M][Module A M][Module K M][IsScalarTower K A M]
  {N₁ N₂:Submodule A M}(hc:IsCompl N₁ N₂)(h:C_P v src tgt s C j₀ M) :
  C_P v src tgt s C j₀ N₁∨C_P v src tgt s C j₀ N₂:=by
 obtain⟨y,ψ,h1,h2,h3⟩:=h;have key:∀(N N':Submodule A M) (hc:IsCompl N N'),ψ j₀ (N.projectionOnto N' hc (y j₀):M)≠0→ C_P v src tgt s C j₀ N:=by
  intro N N' hc h;refine⟨fun j=>N.projectionOnto N' hc (y j),fun j=>ψ j ∘ₗ (N.subtype.restrictScalars K),fun e j hj=>?_,fun e j hj z=>?_,h⟩
  ·rw[←map_smul,h1 e j hj,map_sum];refine QT rfl fun k _=>?_;exact((N.projectionOnto N' hc).restrictScalars K).map_smul _ _
  ·exact h2 e j hj z
 have e4:(N₁.projectionOnto N₂ hc (y j₀):M)+N₂.projectionOnto N₁ hc.symm (y j₀)=y j₀ :=Submodule.projection_add_projection_eq_self hc (y j₀);by_cases h5:ψ j₀ (N₁.projectionOnto N₂ hc (y j₀):M)=0
 ·refine Or.inr (key _ _ hc.symm fun h6=>h3 ?_);rw[←e4,map_add,h5,h6,add_zero]
 ·exact Or.inl (key _ _ hc h5)
theorem WV [FiniteDimensional K A](d:ℕ):∀(M:Type) [AddCommGroup M][Module A M]
  [Module K M][IsScalarTower K A M][Q1 A M],Q0 K M≤ d → C_P v src tgt s C j₀ M → ∃(N:Type) (_:AddCommGroup N) (_:Module A N) (_:Module K N) (_:IsScalarTower K A N),Q1 A N∧IsIndecomposable A N∧C_P v src tgt s C j₀ N:=by
 induction d with
 | zero =>
  intro M _ _ _ _ _ hd ⟨y,ψ,_,_,h2⟩
  have:Q1 K M:=Module.Finite.trans A M
  have:Subsingleton M:=Module.finrank_zero_iff.1 (Nat.le_zero.1 hd)
  exact absurd (by rw[Subsingleton.elim (y j₀) 0,map_zero]) h2
 | succ d ih =>
  intro M _ _ _ _ _ hd hs
  have:Q1 K M:=Module.Finite.trans A M
  have:IsNoetherianRing A:=IsNoetherianRing.of_finite K A
  by_cases hi:IsIndecomposable A M
  ·exact⟨M,_,_,_,‹_›,‹_›,hi,hs⟩
  have hnt:Nontrivial M:=by
   by_contra h;rw[not_nontrivial_iff_subsingleton]at h;obtain⟨y,ψ,_,_,h2⟩:=hs;exact h2 (by rw[Subsingleton.elim (y j₀) 0,map_zero])
  simp only[IsIndecomposable,hnt,true_and,not_forall,not_or]at hi;obtain⟨N₁,N₂,hc,hN₁,hN₂⟩:=hi;have key:∀N N':Submodule A M,IsCompl N N'→ N'≠⊥→ Q0 K N≤ d:=by
   intro N N' hc hN';have hlt:N.restrictScalars K < ⊤:=by
    rw[lt_top_iff_ne_top];intro h
    have:N=⊤:=by
     rw[eq_top_iff];intro x _
     have:x∈N.restrictScalars K:=h▸QR
     exact this
    exact hN' (by simpa[this]using hc.inf_eq_bot)
   have h3:Q0 K N < Q0 K M:=Submodule.finrank_lt hlt.ne;omega
  rcases WU hc hs with hz|hz
  ·exact ih N₁ (key _ _ hc hN₂) hz
  ·exact ih N₂ (key _ _ hc.symm hN₁) hz
theorem XQ [DecidableEq J](Φ:J→ J→ A →ₗ[K] K)
  (hR:∀e j,v j=src e→ ∀a j',Φ j j' (a*s e)=∑ k,C e j k*Φ k j' a)
  (hL:∀e j',v j'=tgt e→ ∀a j,Φ j j' (s e*a)=∑ k,C e k j'*Φ j k a)
  (h0:Φ j₀ j₀ 1≠0) :
  ∃(M:Type) (_:AddCommGroup M) (_:Module A M) (_:Module K M) (_:IsScalarTower K A M),Q1 A M∧C_P v src tgt s C j₀ M:=by
 classical
 let g:J→ (J→ A) →ₗ[K] K:=fun j'=>∑ j,Φ j j' ∘ₗ LinearMap.proj j;have hg:∀j' a,g j' a=∑ j,Φ j j' (a j):=fun j' a=>by simp[g]
 let N:Submodule A (J→ A) :=
  {carrier:={a|∀b:A,∀j',g j' (b•a)=0}
   add_mem':=by
    intro a a' h h' b j';rw[smul_add,map_add,h b j',h' b j',add_zero]
   zero_mem':=by intro b j';rw[smul_zero,map_zero]
   smul_mem':=by
    intro c a h b j';rw[smul_smul];exact h _ _ }
 have hN:∀a,a∈N↔∀b:A,∀j',g j' (b•a)=0:=fun a=>Iff.rfl;let ψ:J→ ((J→ A) ⧸ N) →ₗ[K] K:=fun j' =>
  (N.restrictScalars K).liftQ (g j') (fun a ha=>by
   have:=ha 1 j'
   rwa [one_smul]at this) ∘ₗ (Submodule.Quotient.restrictScalarsEquiv K N).symm.toLinearMap
 have hψ:∀j' a,ψ j' (N.mkQ a)=g j' a:=fun j' a=>rfl;refine⟨(J→ A) ⧸ N,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,fun j=>N.mkQ (Pi.single j 1),ψ,fun e j hj=>?_,fun e j hj z=>?_,?_⟩
 ·have e1:∑ k,C e j k•N.mkQ (Pi.single k (1:A)) =
    N.mkQ (∑ k,C e j k•Pi.single k (1:A)):=by
   rw[map_sum];rfl
  rw[e1,←map_smul,←sub_eq_zero,←map_sub,Submodule.mkQ_apply,QP,hN];intro b j';rw[smul_sub,map_sub,sub_eq_zero,hg,hg,QQ j,]
  ·have h1:=hR e j hj b j';simp only[Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one];rw[h1];refine QT rfl fun k _=>?_;rw[Finset.sum_apply,QQ k]
   ·simp
   ·intro l _ hl;simp[Pi.single_eq_of_ne hl.symm]
   ·simp
  ·intro l _ hl;simp[Pi.single_eq_of_ne hl]
  ·simp
 ·obtain⟨a,rfl⟩:=N.mkQ_surjective z;rw[←map_smul];simp only[hψ,hg,Pi.smul_apply,smul_eq_mul,hL e j hj,Finset.mul_sum];exact Finset.sum_comm
 ·rw[hψ,hg,QQ j₀]
  ·simpa using h0
  ·intro l _ hl;simp[Pi.single_eq_of_ne hl]
  ·simp
theorem cleave [FiniteDimensional K A][DecidableEq J](hrep:RepFinite A)
  (v:J→ I)(src tgt:Ar→ I)(s:Ar→ A)(C:K→ Ar→ J→ J→ K)
  (Φ:K→ J→ J→ A →ₗ[K] K)(j₀:J)(S:Set K)(hS:S.Infinite)
  (hR:∀l∈S,∀e j,v j=src e→ ∀a j',Φ l j j' (a*s e)=∑ k,C l e j k*Φ l k j' a)
  (hL:∀l∈S,∀e j',v j'=tgt e→ ∀a j,Φ l j j' (s e*a)=∑ k,C l e k j'*Φ l j k a)
  (h0:∀l∈S,Φ l j₀ j₀ 1≠0)
  (horth:∀l∈S,∀m∈S,l≠m→ ∀F:J→ J→ K,(∀e j j',v j=src e→ v j'=tgt e → ∑ k,C l e j k*F k j'=∑ k,F j k*C m e k j')→ F j₀ j₀=0):False:=by
 classical
 obtain⟨n,X,hX⟩:=hrep;let _:∀i,Module K (X i):=fun i=>Module.compHom (X i) (algebraMap K A);have hT:∀i,IsScalarTower K A (X i):=fun i=>⟨fun a b m=>by
  change (a•b)•m=algebraMap K A a•(b•m);rw[Algebra.smul_def,mul_smul]⟩
 have h1:∀l∈S,∃i,Q1 A (X i)∧C_P v src tgt s (C l) j₀ (X i):=by
  intro l hl;obtain⟨M,_,_,_,_,hf,hs⟩:=XQ (Φ l) (hR l hl) (hL l hl) (h0 l hl);obtain⟨N,_,_,_,_,hf',hi,hs'⟩:=WV (Q0 K M) M le_rfl hs;obtain⟨i,⟨f⟩⟩:=hX (ModuleCat.of A N) hf' hi;exact⟨i,Module.Finite.equiv f,WT f hs'⟩
 refine hS (Set.Finite.subset (Set.finite_iUnion fun i:Fin n =>
  (?_:{l|l∈S∧Q1 A (X i)∧C_P v src tgt s (C l) j₀ (X i)}.Finite))
  fun l hl=>?_)
 ·by_cases hf:Q1 A (X i)
  ·have:Q1 K (X i):=Module.Finite.trans A (X i)
   have h2:∀l:{l|l∈S∧Q1 A (X i)∧C_P v src tgt s (C l) j₀ (X i)},C_P v src tgt s (C l) j₀ (X i):=fun l=>l.2.2.2;choose y ψ e1 e2 e3 using h2;have hz:∀l m,l≠m→ ψ m j₀ (y l j₀)=0:=by
    intro l m hlm;refine horth l l.2.1 m m.2.1 (fun h=>hlm (Subtype.ext h)) (fun j j'=>ψ m j' (y l j)) ?_;intro e j j' hj hj';have a1:=e2 m e j' hj' (y l j);rw[e1 l e j hj,map_sum]at a1;simp only[map_smul,smul_eq_mul]at a1;rw[a1];exact QT rfl fun k _=>mul_comm _ _
   have hli:LinearIndependent K fun l=>y l j₀:=by
    rw[linearIndependent_iff'];intro s g hg l hl;have a1:=congrArg (ψ l j₀) hg;rw[map_sum,map_zero,QQ l]at a1
    ·rw[map_smul,smul_eq_mul]at a1;exact(mul_eq_zero.1 a1).resolve_right (e3 l)
    ·intro m _ hm;rw[map_smul,hz m l hm,smul_zero]
    ·exact fun h=>absurd hl h
   have:=hli.finite
   exact Set.toFinite _
  ·exact Set.Finite.subset Set.finite_empty fun l hl=>hf hl.2.1
 ·obtain⟨i,hi⟩:=h1 l hl;exact Set.mem_iUnion.2 ⟨i,hl,hi⟩
theorem PU [FiniteDimensional K A][DecidableEq J][DecidableEq I](hrep:RepFinite A)
  (v:J→ I)(src tgt:Ar→ I)(s:Ar→ A)(w:K→ J→ J→ K)
  (π:I→ I→ A →ₗ[K] K)(j₀:J)(S:Set K)(hS:S.Infinite)
  (hπR:∀e k a,π (src e) k (a*s e)=π (tgt e) k a)
  (hπL:∀e k a,π k (tgt e) (s e*a)=π k (src e) a)
  (h1:π (v j₀) (v j₀) 1≠0)(hw0:∀l∈S,w l j₀ j₀≠0)
  (hT:∀l∈S,∀e j j',v j=src e→ π (tgt e) (v j')≠0 → ∑ k,(if v k=tgt e then w l j k*w l k j' else 0)=w l j j')
  (hT':∀l∈S,∀e j j',v j'=tgt e→ π (v j) (src e)≠0 → ∑ k,(if v k=src e then w l j k*w l k j' else 0)=w l j j')
  (horth:∀l∈S,∀m∈S,l≠m→ ∀F:J→ J→ K,(∀e j j',v j=src e→ v j'=tgt e → ∑ k,(if v k=tgt e then w l j k*F k j' else 0) =
     ∑ k,(if v k=src e then F j k*w m k j' else 0))→ F j₀ j₀=0):False:=by
 refine cleave hrep v src tgt s (fun l e j k=>if v j=src e∧v k=tgt e then w l j k else 0)
  (fun l j j'=>w l j j'•π (v j) (v j')) j₀ S hS ?_ ?_ ?_ ?_
 ·intro l hl e j hj a j';simp only[LinearMap.smul_apply,smul_eq_mul,hj,true_and,hπR];by_cases h:π (tgt e) (v j')=0
  ·rw[h,LinearMap.zero_apply,mul_zero,Finset.sum_eq_zero];intro k _
   split_ifs with hk
   ·rw[hk,h];simp
   ·simp
  ·rw[←hT l hl e j j' hj h,Finset.sum_mul];refine QT rfl fun k _=>?_
   split_ifs with hk
   ·rw[hk];ring
   ·simp
 ·intro l hl e j' hj' a j;simp only[LinearMap.smul_apply,smul_eq_mul,hj',and_true,hπL];by_cases h:π (v j) (src e)=0
  ·rw[h,LinearMap.zero_apply,mul_zero,Finset.sum_eq_zero];intro k _
   split_ifs with hk
   ·rw[hk,h];simp
   ·simp
  ·rw[←hT' l hl e j j' hj' h,Finset.sum_mul];refine QT rfl fun k _=>?_
   split_ifs with hk
   ·rw[hk];ring
   ·simp
 ·intro l hl;simpa using⟨hw0 l hl,h1⟩
 ·intro l hl m hm hlm F hF;refine horth l hl m hm hlm F fun e j j' hj hj'=>?_
  have:=hF e j j' hj hj'
  simpa only[hj,hj',true_and,and_true,ite_mul,zero_mul,mul_ite,mul_zero]using this
end Cleave
section Star
variable {K A:Type} [Field K][Ring A][Algebra K A]
abbrev YK (m k:ℕ):Type:=Fin (m+1) ⊕ (Fin k × ℕ)
abbrev J6 (m k n R:ℕ) (L:Fin k→ Fin n→ ℕ):Type :=(Fin (m+1) × Fin n) ⊕ {p:Fin k × Fin R × Fin n // p.2.1.val < L p.1 p.2.2}
abbrev YP (m k:ℕ) (len:Fin k→ ℕ):Type:=Fin m ⊕ {p:Fin k × ℕ // p.2 < len p.1}
variable {m k n R:ℕ}{L:Fin k→ Fin n→ ℕ}{len:Fin k→ ℕ}
def YT:J6 m k n R L→ YK m k
 | .inl p=>.inl p.1
 | .inr p=>.inr (p.1.1,p.1.2.1.val)
def YM (att:Fin k→ Fin (m+1)):YP m k len→ YK m k
 | .inl t=>.inl t.castSucc
 | .inr ⟨(i,0),_⟩=>.inl (att i)
 | .inr ⟨(i,r+1),_⟩=>.inr (i,r)
def YJ:YP m k len→ YK m k
 | .inl t=>.inl t.succ
 | .inr p=>.inr p.1
def YG (oc:Fin m→ Bool)(o:Fin k→ ℕ→ Bool):YP m k len→ Bool
 | .inl t=>oc t
 | .inr p=>o p.1.1 p.1.2
def YC (att:Fin k→ Fin (m+1))(oc:Fin m→ Bool)(o:Fin k→ ℕ→ Bool)
  (e:YP m k len):YK m k:=if YG oc o e then YJ e else YM att e
def YB (att:Fin k→ Fin (m+1))(oc:Fin m→ Bool)(o:Fin k→ ℕ→ Bool)
  (e:YP m k len):YK m k:=if YG oc o e then YM att e else YJ e
def LH (B:Fin k→ Matrix (Fin n) (Fin n) K):J6 m k n R L→ Fin n→ K
 | .inl p=>fun c=>if p.2=c then 1 else 0
 | .inr p=>fun c=>B p.1.1 p.1.2.2 c
def NN (B':Fin k→ Matrix (Fin n) (Fin n) K):J6 m k n R L→ Fin n→ K
 | .inl p=>fun c=>if c=p.2 then 1 else 0
 | .inr p=>fun c=>B' p.1.1 c p.1.2.2
def J3 (B B':Fin k→ Matrix (Fin n) (Fin n) K)(j j':J6 m k n R L):K :=∑ c,LH B j c*NN B' j' c
theorem KT (f:J6 m k n R L→ K)(t:Fin (m+1)) :
  ∑ j,(if YT j=.inl t then f j else 0)=∑ c,f (.inl (t,c)):=by
 rw[Fintype.sum_sum_type];simp only[YT,Sum.inl.injEq,reduceCtorEq,if_false,Finset.sum_const_zero,add_zero];rw[Fintype.sum_prod_type,QQ t]
 ·simp
 ·intro b _ hb;simp[hb]
 ·simp
theorem KU (f:J6 m k n R L→ K)(i:Fin k)(r:Fin R) :
  ∑ j,(if YT j=.inr (i,r.val) then f j else 0) =
   ∑ q,if h:r.val < L i q then f (.inr ⟨(i,r,q),h⟩) else 0:=by
 classical
 rw[Fintype.sum_sum_type];simp only[YT,reduceCtorEq,if_false,Finset.sum_const_zero,zero_add,Sum.inr.injEq,Prod.mk.injEq];rw[←Finset.sum_filter,←Finset.sum_filter_add_sum_filter_not Finset.univ
  (fun q=>r.val < L i q),Finset.sum_eq_zero (s:={q|¬r.val < L i q})
  (fun q hq=>dif_neg (Finset.mem_filter.1 hq).2),add_zero]
 symm
 refine Finset.sum_bij (fun q hq=>⟨(i,r,q),(Finset.mem_filter.1 hq).2⟩) ?_ ?_ ?_ ?_
 ·intro q hq;simp
 ·intro q hq q' hq' h;simpa using h
 ·rintro⟨⟨i',r',q'⟩,hq'⟩ h;simp only[Finset.mem_filter,QV,true_and]at h;obtain⟨rfl,h⟩:=h;obtain rfl:=Fin.ext h;exact⟨q',by simpa using hq',rfl⟩
 ·intro q hq;rw[dif_pos (Finset.mem_filter.1 hq).2]
theorem L8 (B B':Fin k→ Matrix (Fin n) (Fin n) K)(j:J6 m k n R L)(t:Fin (m+1))
  (c:Fin n):J3 B B' j (.inl (t,c))=LH B j c:=by
 simp[J3,NN]
theorem TO (B B':Fin k→ Matrix (Fin n) (Fin n) K)(j:J6 m k n R L)(t:Fin (m+1))
  (c:Fin n):J3 B B' (.inl (t,c)) j=NN B' j c:=by
 simp[J3,LH]
theorem JY {B B':Fin k→ Matrix (Fin n) (Fin n) K}(hB:∀i,B i*B' i=1)
  (i:Fin k)(r r':Fin R)(q q':Fin n)(h:r.val < L i q)(h':r'.val < L i q') :
  J3 (m:=m) B B' (.inr ⟨(i,r,q),h⟩) (.inr ⟨(i,r',q'),h'⟩)=if q=q' then 1 else 0:=by
 have:=congrFun (congrFun (hB i) q) q'
 rw[Matrix.mul_apply,Matrix.one_apply]at this;exact this
theorem TP {B B':Fin k→ Matrix (Fin n) (Fin n) K}(hB:∀i,B i*B' i=1)
  (u:YK m k)(j j':J6 m k n R L)
  (hu:∀i r,u=.inr (i,r)→ ∃r',r≤ r'∧(YT j=.inr (i,r')∨YT j'=.inr (i,r'))) :
  ∑ x,(if YT x=u then J3 B B' j x*J3 B B' x j' else 0)=J3 B B' j j':=by
 rcases u with t|⟨i,r⟩
 ·rw[KT];simp only[L8,TO];rfl
 ·obtain⟨r',hr,h⟩:=hu i r rfl;have hr':r' < R:=by
   rcases h with h|h
   ·rcases j with j|⟨⟨i',r₁,q⟩,hq⟩
    ·simp[YT]at h
    ·simp only[YT,Sum.inr.injEq,Prod.mk.injEq]at h;rw[←h.2];exact r₁.2
   ·rcases j' with j|⟨⟨i',r₁,q⟩,hq⟩
    ·simp[YT]at h
    ·simp only[YT,Sum.inr.injEq,Prod.mk.injEq]at h;rw[←h.2];exact r₁.2
  rw[KU _ i ⟨r,by omega⟩]
  rcases h with h|h
  ·rcases j with j|⟨⟨i',r₁,q⟩,hq⟩
   ·simp[YT]at h
   ·simp only[YT,Sum.inr.injEq,Prod.mk.injEq]at h;obtain⟨rfl,rfl⟩:=h;simp only at hq;rw[QQ q]
    ·rw[dif_pos (by simp only;omega),JY hB,if_pos rfl,one_mul]
     rfl
    ·intro q' _ hq'
     split_ifs with h
     ·rw[JY hB,if_neg hq'.symm,zero_mul]
     ·rfl
    ·simp
  ·rcases j' with j'|⟨⟨i',r₁,q⟩,hq⟩
   ·simp[YT]at h
   ·simp only[YT,Sum.inr.injEq,Prod.mk.injEq]at h;obtain⟨rfl,rfl⟩:=h;simp only at hq;rw[QQ q]
    ·rw[dif_pos (by simp only;omega),JY hB,if_pos rfl,mul_one]
     rfl
    ·intro q' _ hq'
     split_ifs with h
     ·rw[JY hB,if_neg hq',mul_zero]
     ·rfl
    ·simp
theorem WW {B B' C C':Fin k→ Matrix (Fin n) (Fin n) K}(hB:∀i,B i*B' i=1)
  (hC:∀i,C i*C' i=1)(hlen:∀i,len i≤ R)(att:Fin k→ Fin (m+1))
  (oc:Fin m→ Bool)(o:Fin k→ ℕ→ Bool)(F:J6 m k n R L→ J6 m k n R L→ K)
  (hF:∀(e:YP m k len) j j',YT j=YC att oc o e→ YT j'=YB att oc o e → ∑ x,(if YT x=YB att oc o e then J3 B B' j x*F x j' else 0) =
    ∑ x,(if YT x=YC att oc o e then F j x*J3 C C' x j' else 0))
  (F0:Matrix (Fin n) (Fin n) K)(i:Fin k)
  (h0:∀c c',F (.inl (att i,c)) (.inl (att i,c'))=F0 c c')(d:ℕ)(hd:d < len i) :
  ∀q q',d≤ L i q→ d≤ L i q' → (o i d=true→ ∀h:d < L i q,(B i*F0*C' i) q q'=if h':d < L i q' then
    F (.inr ⟨(i,⟨d,hd.trans_le (hlen i)⟩,q),h⟩) (.inr ⟨(i,⟨d,hd.trans_le (hlen i)⟩,q'),h'⟩)
    else 0) ∧(o i d=false→ ∀h':d < L i q',(B i*F0*C' i) q q'=if h:d < L i q then
    F (.inr ⟨(i,⟨d,hd.trans_le (hlen i)⟩,q),h⟩) (.inr ⟨(i,⟨d,hd.trans_le (hlen i)⟩,q'),h'⟩)
    else 0):=by
 classical
 have hBe:∀i q q',∑ c,B i q c*B' i c q'=if q=q' then 1 else 0:=fun i q q'=>by
  have:=congrFun (congrFun (hB i) q) q'
  rwa [Matrix.mul_apply,Matrix.one_apply]at this
 have hCe:∀i q q',∑ c,C i q c*C' i c q'=if q=q' then 1 else 0:=fun i q q'=>by
  have:=congrFun (congrFun (hC i) q) q'
  rwa [Matrix.mul_apply,Matrix.one_apply]at this
 induction d with
 | zero =>
  intro q q' _ _;refine⟨fun ho h=>?_,fun ho h'=>?_⟩
  ·have key:∀c',∑ c,B i q c*F0 c c'=∑ x,(if h':0 < L i x then
     F (.inr ⟨(i,⟨0,hd.trans_le (hlen i)⟩,q),h⟩)
      (.inr ⟨(i,⟨0,hd.trans_le (hlen i)⟩,x),h'⟩) else 0)*C i x c':=by
    intro c'
    have:=hF (.inr ⟨(i,0),hd⟩) (.inr ⟨(i,⟨0,hd.trans_le (hlen i)⟩,q),h⟩)
     (.inl (att i,c')) (by simp[YC,YG,ho,YJ,YT])
     (by simp[YB,YG,ho,YM,YT])
    have e1:YB att oc o (.inr ⟨(i,0),hd⟩:YP m k len)=.inl (att i):=by simp[YB,YG,ho,YM]
    have e2:YC att oc o (.inr ⟨(i,0),hd⟩:YP m k len) =
      .inr (i,(⟨0,hd.trans_le (hlen i)⟩:Fin R).val):=by
     simp[YC,YG,ho,YJ]
    rw[e1,e2,KT,KU]at this;simp only[L8,h0]at this;refine this.trans (QT rfl fun x _=>?_)
    split_ifs with hx
    ·rfl
    ·simp
   rw[Matrix.mul_apply];simp only[Matrix.mul_apply,key,Finset.sum_mul,QA];rw[Finset.sum_comm];simp only[←Finset.mul_sum,hCe,mul_ite,mul_one,mul_zero];rw[Finset.sum_ite_eq' Finset.univ q'];simp
  ·have key:∀c,∑ x,B' i c x*(if h:0 < L i x then
     F (.inr ⟨(i,⟨0,hd.trans_le (hlen i)⟩,x),h⟩)
      (.inr ⟨(i,⟨0,hd.trans_le (hlen i)⟩,q'),h'⟩) else 0) =
     ∑ c',F0 c c'*C' i c' q':=by
    intro c
    have:=hF (.inr ⟨(i,0),hd⟩) (.inl (att i,c))
     (.inr ⟨(i,⟨0,hd.trans_le (hlen i)⟩,q'),h'⟩) (by simp[YC,YG,ho,YM,YT])
     (by simp[YB,YG,ho,YJ,YT])
    have e1:YC att oc o (.inr ⟨(i,0),hd⟩:YP m k len)=.inl (att i):=by simp[YC,YG,ho,YM]
    have e2:YB att oc o (.inr ⟨(i,0),hd⟩:YP m k len) =
      .inr (i,(⟨0,hd.trans_le (hlen i)⟩:Fin R).val):=by
     simp[YB,YG,ho,YJ]
    rw[e1,e2,KT,KU]at this;simp only[TO,h0]at this;refine Eq.trans (QT rfl fun x _=>?_) this
    split_ifs with hx
    ·rfl
    ·simp
   rw[Matrix.mul_assoc,Matrix.mul_apply];simp only[Matrix.mul_apply,←key,Finset.mul_sum,←QA];rw[Finset.sum_comm];simp only[←Finset.sum_mul,hBe,ite_mul,one_mul,zero_mul];rw[Finset.sum_ite_eq Finset.univ q];simp
 | succ d ih =>
  have hd':d < len i:=by omega
  have hdR:d < R:=hd'.trans_le (hlen i);have hdR':d+1 < R:=hd.trans_le (hlen i);have hG:∀q q' (h:d < L i q) (h':d < L i q'),F (.inr ⟨(i,⟨d,hdR⟩,q),h⟩)
    (.inr ⟨(i,⟨d,hdR⟩,q'),h'⟩)=(B i*F0*C' i) q q':=by
   intro q q' h h';have h1:=ih hd' q q' h.le h'.le
   cases ho:o i d
   ·rw[h1.2 ho h',dif_pos h]
   ·rw[h1.1 ho h,dif_pos h']
  intro q q' hq hq';refine⟨fun ho h=>?_,fun ho h'=>?_⟩
  ·have:=hF (.inr ⟨(i,d+1),hd⟩) (.inr ⟨(i,⟨d+1,hdR'⟩,q),h⟩)
    (.inr ⟨(i,⟨d,hdR⟩,q'),hq'⟩) (by simp[YC,YG,ho,YJ,YT])
    (by simp[YB,YG,ho,YM,YT])
   have e1:YB att oc o (.inr ⟨(i,d+1),hd⟩:YP m k len) =
     .inr (i,(⟨d,hdR⟩:Fin R).val):=by simp[YB,YG,ho,YM]
   have e2:YC att oc o (.inr ⟨(i,d+1),hd⟩:YP m k len) =
     .inr (i,(⟨d+1,hdR'⟩:Fin R).val):=by simp[YC,YG,ho,YJ]
   rw[e1,e2,KU,KU,QQ q,QQ q']at this
   ·rw[dif_pos (show d < L i q from hq),JY hB,if_pos rfl,one_mul,hG]at this;rw[this]
    split_ifs with h2
    ·rw[JY hC,if_pos rfl,mul_one]
    ·rfl
   ·intro x _ hx
    split_ifs with h2
    ·rw[JY hC,if_neg hx,mul_zero]
    ·rfl
   ·simp
   ·intro x _ hx
    split_ifs with h2
    ·rw[JY hB,if_neg hx.symm,zero_mul]
    ·rfl
   ·simp
  ·have:=hF (.inr ⟨(i,d+1),hd⟩) (.inr ⟨(i,⟨d,hdR⟩,q),hq⟩)
    (.inr ⟨(i,⟨d+1,hdR'⟩,q'),h'⟩) (by simp[YC,YG,ho,YM,YT])
    (by simp[YB,YG,ho,YJ,YT])
   have e1:YC att oc o (.inr ⟨(i,d+1),hd⟩:YP m k len) =
     .inr (i,(⟨d,hdR⟩:Fin R).val):=by simp[YC,YG,ho,YM]
   have e2:YB att oc o (.inr ⟨(i,d+1),hd⟩:YP m k len) =
     .inr (i,(⟨d+1,hdR'⟩:Fin R).val):=by simp[YB,YG,ho,YJ]
   rw[e1,e2,KU,KU,QQ q,QQ q']at this
   ·rw[dif_pos (show d < L i q' from hq'),JY hC,if_pos rfl,mul_one,hG]at this;rw[←this]
    split_ifs with h2
    ·rw[JY hB,if_pos rfl,one_mul]
    ·rfl
   ·intro x _ hx
    split_ifs with h2
    ·rw[JY hC,if_neg hx,mul_zero]
    ·rfl
   ·simp
   ·intro x _ hx
    split_ifs with h2
    ·rw[JY hB,if_neg hx.symm,zero_mul]
    ·rfl
   ·simp
theorem NP [FiniteDimensional K A](hrep:RepFinite A)(hlen:∀i,len i≤ R)
  (hL:∀i q,L i q≤ len i)(att:Fin k→ Fin (m+1))(oc:Fin m→ Bool)
  (o:Fin k→ ℕ→ Bool)(s:YP m k len→ A)(π:YK m k→ YK m k→ A →ₗ[K] K)
  (hπR:∀e u a,π (YC att oc o e) u (a*s e)=π (YB att oc o e) u a)
  (hπL:∀e u a,π u (YB att oc o e) (s e*a)=π u (YC att oc o e) a)
  (hZ:∀i r,r < len i→ o i r=false→ ∀u,π (.inr (i,r)) u≠0 → ∃r',r≤ r'∧u=.inr (i,r'))
  (hZ':∀i r,r < len i→ o i r=true→ ∀u,π u (.inr (i,r))≠0 → ∃r',r≤ r'∧u=.inr (i,r'))
  (h1:π (.inl 0) (.inl 0) 1≠0)(S:Set K)(hS:S.Infinite)
  (B B':K→ Fin k→ Matrix (Fin n) (Fin n) K)(hB:∀l∈S,∀i,B l i*B' l i=1)
  (c₀:Fin n)
  (hflag:∀l∈S,∀l'∈S,l≠l'→ ∀F0:Matrix (Fin n) (Fin n) K,(∀i q q',L i q < L i q'→ (o i (L i q)=false→ (B l i*F0*B' l' i) q q'=0) ∧(o i (L i q)=true→ (B l i*F0*B' l' i) q' q=0))→ F0 c₀ c₀=0):False:=by
 classical
 refine PU hrep (YT (m:=m) (n:=n) (R:=R) (L:=L)) (YC att oc o)
  (YB att oc o) s (fun l=>J3 (B l) (B' l)) π (.inl (0,c₀)) S hS hπR hπL h1 ?_ ?_ ?_ ?_
 ·intro l _;simp[J3,LH,NN]
 ·intro l hl e j j' hj h;refine TP (hB l hl) _ j j' fun i r hu=>?_;rw[hu]at h;rcases e with t|⟨⟨i',r₁⟩,hr⟩
  ·cases ho:oc t <;> simp[YB,YG,ho,YM,YJ]at hu
  ·cases ho:o i' r₁
   ·simp only[YB,YG,ho,YJ,Bool.false_eq_true,if_false,Sum.inr.injEq,Prod.mk.injEq]at hu;obtain⟨rfl,rfl⟩:=hu;obtain⟨r',h2,h3⟩:=hZ _ _ hr ho _ h;exact⟨r',h2,Or.inr h3⟩
   ·cases r₁ with
    | zero=>simp[YB,YG,ho,YM]at hu
    | succ r₁ =>
     simp only[YB,YG,ho,YM,if_true,Sum.inr.injEq,Prod.mk.injEq]at hu;obtain⟨rfl,rfl⟩:=hu;refine⟨r₁+1,Nat.le_succ _,Or.inl (hj.trans ?_)⟩;simp[YC,YG,ho,YJ]
 ·intro l hl e j j' hj h;refine TP (hB l hl) _ j j' fun i r hu=>?_;rw[hu]at h;rcases e with t|⟨⟨i',r₁⟩,hr⟩
  ·cases ho:oc t <;> simp[YC,YG,ho,YM,YJ]at hu
  ·cases ho:o i' r₁
   ·cases r₁ with
    | zero=>simp[YC,YG,ho,YM]at hu
    | succ r₁ =>
     simp only[YC,YG,ho,YM,Bool.false_eq_true,if_false,Sum.inr.injEq,Prod.mk.injEq]at hu;obtain⟨rfl,rfl⟩:=hu;refine⟨r₁+1,Nat.le_succ _,Or.inr (hj.trans ?_)⟩;simp[YB,YG,ho,YJ]
   ·simp only[YC,YG,ho,YJ,if_true,Sum.inr.injEq,Prod.mk.injEq]at hu;obtain⟨rfl,rfl⟩:=hu;obtain⟨r',h2,h3⟩:=hZ' _ _ hr ho _ h;exact⟨r',h2,Or.inl h3⟩
 ·intro l hl l' hl' hll F hF;have hc:∀t:Fin (m+1),∀c c',F (.inl (t,c)) (.inl (t,c')) =
    F (.inl (0,c)) (.inl (0,c')):=by
   intro t
   induction t using Fin.induction with
   | zero=>intro c c';rfl
   | succ t ih =>
    intro c c';rw[←ih]
    cases ho:oc t
    ·have:=hF (.inl t) (.inl (t.castSucc,c)) (.inl (t.succ,c'))
      (by simp[YC,YG,ho,YM,YT]) (by simp[YB,YG,ho,YJ,YT])
     have e1:YC att oc o (.inl t:YP m k len)=.inl t.castSucc:=by simp[YC,YG,ho,YM]
     have e2:YB att oc o (.inl t:YP m k len)=.inl t.succ:=by simp[YB,YG,ho,YJ]
     rw[e1,e2,KT,KT]at this;simpa[L8,LH]using this
    ·have:=hF (.inl t) (.inl (t.succ,c)) (.inl (t.castSucc,c'))
      (by simp[YC,YG,ho,YJ,YT]) (by simp[YB,YG,ho,YM,YT])
     have e1:YC att oc o (.inl t:YP m k len)=.inl t.succ:=by simp[YC,YG,ho,YJ]
     have e2:YB att oc o (.inl t:YP m k len)=.inl t.castSucc:=by simp[YB,YG,ho,YM]
     rw[e1,e2,KT,KT]at this;simpa[L8,LH]using this.symm
  refine hflag l hl l' hl' hll (Matrix.of fun c c'=>F (.inl (0,c)) (.inl (0,c')))
   fun i q q' hqq=>?_
  have hd:L i q < len i:=hqq.trans_le (hL i q');have h2:=fun p p'=>WW (hB l hl) (hB l' hl') hlen att oc o F hF
   (Matrix.of fun c c'=>F (.inl (0,c)) (.inl (0,c'))) i (fun c c'=>hc _ c c') (L i q) hd p p'
  refine⟨fun ho=>?_,fun ho=>?_⟩
  ·rw[(h2 q q' le_rfl hqq.le).2 ho hqq,dif_neg (lt_irrefl _)]
  ·rw[(h2 q' q hqq.le le_rfl).1 ho hqq,dif_neg (lt_irrefl _)]
def JD (o:ℕ→ Bool):List ℕ→ ℕ→ ℕ→ ℕ→ ℕ→ ℕ
 | [],_,_,_,_=>0
 | d :: ds,r,lo,hi,p =>
  if o r=true then (if p < lo+d then JD o ds (r+1) lo (lo+d) p+1 else 0)
  else (if hi≤ p+d then JD o ds (r+1) (hi - d) hi p+1 else 0)
theorem LK (o:ℕ→ Bool)(ds:List ℕ):∀r lo hi p,JD o ds r lo hi p≤ ds.length:=by
 induction ds with
 | nil=>intro r lo hi p;exact le_rfl
 | cons d ds ih =>
  intro r lo hi p;simp only[JD,List.length_cons]
  split_ifs
  ·exact Nat.succ_le_succ (ih _ _ _ _)
  ·exact Nat.zero_le _
  ·exact Nat.succ_le_succ (ih _ _ _ _)
  ·exact Nat.zero_le _
def ZN {n:ℕ}(o:ℕ→ Bool)(L:Fin n→ ℕ)(G:Matrix (Fin n) (Fin n) K):Prop :=∀q q',L q < L q'→ (o (L q)=false→ G q q'=0)∧(o (L q)=true→ G q' q=0)
def KB (b0 b1 b2:Bool)(r:ℕ):Bool:=if r=0 then b0 else if r=1 then b1 else b2
theorem ZO {o o':ℕ→ Bool}(ds:List ℕ):∀r lo hi p,(∀i,r≤ i→ i < r+ds.length→ o i=o' i) → JD o ds r lo hi p=JD o' ds r lo hi p:=by
 induction ds with
 | nil=>intro r lo hi p _;rfl
 | cons d ds ih =>
  intro r lo hi p h;rw[List.length_cons]at h;simp only[JD,h r le_rfl (by omega),fun lo hi=>ih (r+1) lo hi p fun i h1 h2=>h i (by omega) (by omega)]
theorem YY {n:ℕ}(ds:List ℕ)(hds:ds.length≤ 3){o:ℕ→ Bool}{G:Matrix (Fin n) (Fin n) K}
  (h:ZN o (fun q=>JD o ds 0 0 n q) G)(q q':Fin n)
  (hd:∀b0 b1 b2,(JD (KB b0 b1 b2) ds 0 0 n q < JD (KB b0 b1 b2) ds 0 0 n q' ∧KB b0 b1 b2 (JD (KB b0 b1 b2) ds 0 0 n q)=false) ∨
   (JD (KB b0 b1 b2) ds 0 0 n q' < JD (KB b0 b1 b2) ds 0 0 n q ∧KB b0 b1 b2 (JD (KB b0 b1 b2) ds 0 0 n q')=true)):G q q'=0:=by
 have h1:∀i,i < 3→ o i=KB (o 0) (o 1) (o 2) i:=fun i hi=>by
  interval_cases i <;> rfl
 have h2:∀p,JD o ds 0 0 n p=JD (KB (o 0) (o 1) (o 2)) ds 0 0 n p:=fun p =>
  ZO ds 0 0 n p fun i _ hi=>h1 i (by omega)
 have h3:=hd (o 0) (o 1) (o 2);rw[←h2,←h2]at h3;have h4:JD o ds 0 0 n q≤ ds.length:=LK ..;have h5:JD o ds 0 0 n q'≤ ds.length:=LK ..;rcases h3 with⟨h3,h6⟩|⟨h3,h6⟩
 ·exact(h q q' h3).1 (by beta_reduce;rw[h1 _ (by omega)];exact h6)
 ·exact(h q' q h3).2 (by beta_reduce;rw[h1 _ (by omega)];exact h6)
theorem WC [Infinite K][FiniteDimensional K A](hrep:RepFinite A){m:ℕ}
  (att:Fin 4→ Fin (m+1))(oc:Fin m→ Bool)(o:Fin 4→ ℕ→ Bool)
  (s:YP m 4 (fun _=>1)→ A)(π:YK m 4→ YK m 4→ A →ₗ[K] K)
  (hπR:∀e u a,π (YC att oc o e) u (a*s e)=π (YB att oc o e) u a)
  (hπL:∀e u a,π u (YB att oc o e) (s e*a)=π u (YC att oc o e) a)
  (hZ:∀i r,r < 1→ o i r=false→ ∀u,π (.inr (i,r)) u≠0 → ∃r',r≤ r'∧u=.inr (i,r'))
  (hZ':∀i r,r < 1→ o i r=true→ ∀u,π u (.inr (i,r))≠0 → ∃r',r≤ r'∧u=.inr (i,r'))
  (h1:π (.inl 0) (.inl 0) 1≠0):False:=by
 refine NP (n:=2) (R:=1) (L:=fun i q=>JD (o i) [1] 0 0 2 q) hrep
  (fun _=>le_rfl) (fun i q=>LK _ _ _ _ _ _) att oc o s π hπR hπL hZ hZ' h1 Set.univ
  Set.infinite_univ
  (fun l=>![!![1,0;0,1],!![0,1;1,0],!![1,1;0,1],!![1,l;0,1]])
  (fun l=>![!![1,0;0,1],!![0,1;1,0],!![1,-1;0,1],!![1,-l;0,1]]) ?_ 0 ?_
 ·intro l _ i
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>simp[Matrix.mul_apply,Fin.sum_univ_two]
 ·intro l _ l' _ hll F h;have a0:=YY [1] (by decide) (h 0) 0 1 (by decide)
  have a1:=YY [1] (by decide) (h 1) 0 1 (by decide)
  have a2:=YY [1] (by decide) (h 2) 0 1 (by decide)
  have a3:=YY [1] (by decide) (h 3) 0 1 (by decide)
  simp only[Matrix.mul_apply,Fin.sum_univ_two,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.of_apply,mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add]
   at a0 a1 a2 a3
  have:(l - l')*F 0 0=0:=by linear_combination a3 - l*a2 - (1 - l)*a0 - (l - l'*l)*a1
  exact(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hll)
theorem VY [Infinite K][FiniteDimensional K A](hrep:RepFinite A)
  (o:Fin 3→ ℕ→ Bool)(s:YP 0 3 (fun _=>2)→ A)
  (π:YK 0 3→ YK 0 3→ A →ₗ[K] K)
  (hπR:∀e u a,π (YC (fun _=>0) Fin.elim0 o e) u (a*s e) =
   π (YB (fun _=>0) Fin.elim0 o e) u a)
  (hπL:∀e u a,π u (YB (fun _=>0) Fin.elim0 o e) (s e*a) =
   π u (YC (fun _=>0) Fin.elim0 o e) a)
  (hZ:∀i r,r < 2→ o i r=false→ ∀u,π (.inr (i,r)) u≠0 → ∃r',r≤ r'∧u=.inr (i,r'))
  (hZ':∀i r,r < 2→ o i r=true→ ∀u,π u (.inr (i,r))≠0 → ∃r',r≤ r'∧u=.inr (i,r'))
  (h1:π (.inl 0) (.inl 0) 1≠0):False:=by
 refine NP (n:=3) (R:=2) (L:=fun i q=>JD (o i) [2,1] 0 0 3 q) hrep
  (fun _=>le_rfl) (fun i q=>LK _ _ _ _ _ _) _ _ o s π hπR hπL hZ hZ' h1 Set.univ
  Set.infinite_univ
  (fun l=>![!![1,0,0;0,1,0;0,0,1],!![0,0,1;0,1,0;1,0,0],!![1,1,1;0,1,l;0,0,1]])
  (fun l=>![!![1,0,0;0,1,0;0,0,1],!![0,0,1;0,1,0;1,0,0],!![1,-1,l - 1;0,1,-l;0,0,1]]) ?_ 0 ?_
 ·intro l _ i
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>simp[Matrix.mul_apply,Fin.sum_univ_three]
  ring
 ·intro l _ l' _ hll F h;have a1:=YY [2,1] (by decide) (h 0) 0 1 (by decide)
  have a2:=YY [2,1] (by decide) (h 0) 0 2 (by decide)
  have a3:=YY [2,1] (by decide) (h 0) 1 2 (by decide)
  have b1:=YY [2,1] (by decide) (h 1) 0 1 (by decide)
  have b2:=YY [2,1] (by decide) (h 1) 0 2 (by decide)
  have b3:=YY [2,1] (by decide) (h 1) 1 2 (by decide)
  have c1:=YY [2,1] (by decide) (h 2) 0 1 (by decide)
  have c2:=YY [2,1] (by decide) (h 2) 0 2 (by decide)
  have c3:=YY [2,1] (by decide) (h 2) 1 2 (by decide)
  simp only[Matrix.mul_apply,Fin.sum_univ_three,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.of_apply,mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add]
   at a1 a2 a3 b1 b2 b3 c1 c2 c3
  simp only[a1,a2,a3,b1,b2,b3,mul_zero,zero_mul,add_zero,zero_add]at c1 c2 c3
  have:(l - l')*F 0 0=0:=by linear_combination c3 - l*c2 - (l*l' - l')*c1
  exact(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hll)
theorem VZ [Infinite K][FiniteDimensional K A](hrep:RepFinite A)
  (o:Fin 3→ ℕ→ Bool)(s:YP 0 3 ![3,3,1]→ A)
  (π:YK 0 3→ YK 0 3→ A →ₗ[K] K)
  (hπR:∀e u a,π (YC (fun _=>0) Fin.elim0 o e) u (a*s e) =
   π (YB (fun _=>0) Fin.elim0 o e) u a)
  (hπL:∀e u a,π u (YB (fun _=>0) Fin.elim0 o e) (s e*a) =
   π u (YC (fun _=>0) Fin.elim0 o e) a)
  (hZ:∀i r,r < (![3,3,1]:Fin 3→ ℕ) i→ o i r=false→ ∀u,π (.inr (i,r)) u≠0 → ∃r',r≤ r'∧u=.inr (i,r'))
  (hZ':∀i r,r < (![3,3,1]:Fin 3→ ℕ) i→ o i r=true→ ∀u,π u (.inr (i,r))≠0 → ∃r',r≤ r'∧u=.inr (i,r'))
  (h1:π (.inl 0) (.inl 0) 1≠0):False:=by
 refine NP (n:=4) (R:=3)
  (L:=fun i q=>JD (o i) ((![[3,2,1],[3,2,1],[2]]:Fin 3→ List ℕ) i) 0 0 4 q) hrep
  (fun i=>by fin_cases i <;> simp)
  (fun i q=>(LK _ _ _ _ _ _).trans (by fin_cases i <;> simp)) _ _ o s π hπR hπL hZ hZ' h1
  Set.univ Set.infinite_univ
  (fun l=>![!![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1],!![0,0,0,1;0,0,1,0;0,1,0,0;1,0,0,0],!![1,0,1,1;0,1,1,l;0,0,1,0;0,0,0,1]])
  (fun l=>![!![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1],!![0,0,0,1;0,0,1,0;0,1,0,0;1,0,0,0],!![1,0,-1,-1;0,1,-1,-l;0,0,1,0;0,0,0,1]]) ?_ 0 ?_
 ·intro l _ i
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>simp[Matrix.mul_apply,Fin.sum_univ_four]
 ·intro l _ l' _ hll F h;have a1:=YY [3,2,1] (by decide) (h 0) 0 1 (by decide)
  have a2:=YY [3,2,1] (by decide) (h 0) 0 2 (by decide)
  have a3:=YY [3,2,1] (by decide) (h 0) 0 3 (by decide)
  have a4:=YY [3,2,1] (by decide) (h 0) 1 2 (by decide)
  have a5:=YY [3,2,1] (by decide) (h 0) 1 3 (by decide)
  have a6:=YY [3,2,1] (by decide) (h 0) 2 3 (by decide)
  have b1:=YY [3,2,1] (by decide) (h 1) 0 1 (by decide)
  have b2:=YY [3,2,1] (by decide) (h 1) 0 2 (by decide)
  have b3:=YY [3,2,1] (by decide) (h 1) 0 3 (by decide)
  have b4:=YY [3,2,1] (by decide) (h 1) 1 2 (by decide)
  have b5:=YY [3,2,1] (by decide) (h 1) 1 3 (by decide)
  have b6:=YY [3,2,1] (by decide) (h 1) 2 3 (by decide)
  have c1:=YY [2] (by decide) (h 2) 0 2 (by decide)
  have c2:=YY [2] (by decide) (h 2) 0 3 (by decide)
  have c3:=YY [2] (by decide) (h 2) 1 2 (by decide)
  have c4:=YY [2] (by decide) (h 2) 1 3 (by decide)
  simp only[Matrix.mul_apply,Fin.sum_univ_four,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.of_apply,mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add]
   at a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4
  simp only[a1,a2,a3,a4,a5,a6,b1,b2,b3,b4,b5,b6,mul_zero,zero_mul,add_zero,zero_add]at c1 c2 c3 c4
  have:(l - l')*F 0 0=0:=by linear_combination c4 - l*c2 - l'*(c3 - c1)
  exact(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hll)
end Star
section RayPath
variable {P I Ar:Type} [SemigroupWithZero P]
inductive RP (src tgt:Ar→ I) (σ:Ar→ P) (ε:I→ P):I→ I→ P→ Prop
 | nil (u:I):RP src tgt σ ε u u (ε u)
 | cons (e:Ar) (u:I) (p:P):RP src tgt σ ε (tgt e) u p→ RP src tgt σ ε (src e) u (p*σ e)
variable {src tgt:Ar→ I}{σ:Ar→ P}{ε:I→ P}
theorem RP.snoc (hl:∀e,ε (tgt e)*σ e=σ e)(hr:∀e,σ e*ε (src e)=σ e){u w:I}{p:P}
  (h:RP src tgt σ ε u w p):∀e,src e=w→ RP src tgt σ ε u (tgt e) (σ e*p):=by
 induction h with
 | nil u =>
  rintro e rfl;rw[hr,←hl];exact RP.cons e _ _ (RP.nil _)
 | cons e' u p _ ih =>
  intro e he;rw[←QA];exact RP.cons e' _ _ (ih e he)
theorem RP.last (hl:∀e,ε (tgt e)*σ e=σ e)(hr:∀e,σ e*ε (src e)=σ e){u w:I}{p:P}
  (h:RP src tgt σ ε u w p):(u=w∧p=ε u) ∨
   ∃e q,tgt e=w∧RP src tgt σ ε u (src e) q∧p=σ e*q:=by
 induction h with
 | nil u=>exact Or.inl ⟨rfl,rfl⟩
 | cons e u p _ ih =>
  rcases ih with⟨rfl,rfl⟩|⟨e',q,h1,h2,rfl⟩
  ·exact Or.inr ⟨e,ε (src e),rfl,RP.nil _,by rw[hl,hr]⟩
  ·exact Or.inr ⟨e',q*σ e,h1,RP.cons e _ _ h2,QA _ _ _⟩
theorem RP.uniq (ht:∀e e' u p p',src e=src e'→ RP src tgt σ ε (tgt e) u p → RP src tgt σ ε (tgt e') u p'→ e=e')
  (ha:∀e u p,RP src tgt σ ε (tgt e) u p→ u≠src e){u w:I}{p q:P}
  (h:RP src tgt σ ε u w p)(h':RP src tgt σ ε u w q):p=q:=by
 induction h generalizing q with
 | nil u =>
  generalize hw:u=w at h'
  cases h' with
  | nil=>rfl
  | cons e _ p h1=>exact absurd rfl (ha e _ _ h1)
 | cons e u p h1 ih =>
  generalize hw:src e=w at h'
  cases h' with
  | nil=>exact absurd hw.symm (ha e _ _ h1)
  | cons e' _ p' h2 =>
   obtain rfl:=ht e e' _ _ _ hw h1 h2;rw[ih h2]
theorem ZP {K A:Type} [Field K][Ring A][Algebra K A](b:P→ A)
  (hbm:∀s t,b s*b t=b (s*t))(hb0:b 0=0)
  (hli:LinearIndependent K fun s:{s:P // s≠0}=>b s)
  (hsp:⊤≤ Q4 K (Set.range fun s:{s:P // s≠0}=>b s))
  (hcl:∀x y z:P,x*y=x*z→ x*y≠0→ y=z)
  (hcr:∀x y z:P,y*x=z*x→ y*x≠0→ y=z)
  (hl:∀e,ε (tgt e)*σ e=σ e)(hr:∀e,σ e*ε (src e)=σ e)
  (hε:∀u,ε u*ε u=ε u)
  (hne:∀e t u,σ e*t≠ε u∧t*σ e≠ε u)
  (ht:∀e e' u p p',src e=src e'→ RP src tgt σ ε (tgt e) u p → RP src tgt σ ε (tgt e') u p'→ e=e')
  (ha:∀e u p,RP src tgt σ ε (tgt e) u p→ u≠src e)
  (h0:∀u w p,RP src tgt σ ε u w p→ p≠0)
  (hc:∀e e',e≠e'→ src e=src e'→ ∀u p,RP src tgt σ ε (tgt e') u p → ∀t,t*σ e≠p*σ e')
  (hc':∀e e',e≠e'→ tgt e=tgt e'→ ∀u p,RP src tgt σ ε u (src e') p → ∀t,σ e*t≠σ e'*p) :
  ∃π:I→ I→ A →ₗ[K] K,(∀e u a,π (src e) u (a*b (σ e))=π (tgt e) u a) ∧(∀e u a,π u (tgt e) (b (σ e)*a)=π u (src e) a) ∧(∀u w,π u w≠0→ ∃p,RP src tgt σ ε u w p)∧∀u,π u u 1≠0:=by
 classical
 let B:=Module.Basis.mk hli hsp;have hB:∀s,B s=b s:=fun s=>Module.Basis.mk_apply hli hsp s;obtain⟨κ,hκ⟩:∃κ:P→ A →ₗ[K] K,∀s t,κ s (b t)=if s=t∧s≠0 then 1 else 0:=by
  refine⟨fun s=>if h:s≠0 then B.coord ⟨s,h⟩ else 0,fun s t=>?_⟩
  by_cases hs:s≠0
  ·by_cases h2:t=0
   ·subst h2;rw[hb0,map_zero,if_neg (fun h=>h.2 h.1)]
   ·change (if h:s≠0 then B.coord ⟨s,h⟩ else 0) (b t)=_
    rw[dif_pos hs,←hB ⟨t,h2⟩,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply];simp only[Subtype.mk.injEq,hs,ne_eq,not_false_eq_true,and_true,eq_comm]
  ·simp[hs]
 let p:I→ I→ P:=fun u w=>if h:∃p,RP src tgt σ ε u w p then h.choose else 0
 have hp:∀{u w q},RP src tgt σ ε u w q→ p u w=q:=by
  intro u w q h;have h1:∃p,RP src tgt σ ε u w p:=⟨q,h⟩;simp only[p,dif_pos h1];exact RP.uniq ht ha h1.choose_spec h
 have hp0:∀{u w},p u w≠0→ RP src tgt σ ε u w (p u w):=by
  intro u w h;by_cases h1:∃q,RP src tgt σ ε u w q
  ·obtain⟨q,h2⟩:=h1;rwa [hp h2]
  ·exact absurd (dif_neg h1) h
 refine⟨fun u w=>κ (p u w),fun e u a=>?_,fun e u a=>?_,fun u w h=>?_,fun u=>?_⟩
 ·refine congrFun (congrArg DFunLike.coe (B.ext (f₁:=κ (p (src e) u) ∘ₗ Q7 K
   (b (σ e))) (f₂:=κ (p (tgt e) u)) fun t=>?_)) a
  rw[QN,LinearMap.mulRight_apply,hB,hbm,hκ,hκ];refine if_congr ⟨fun h=>?_,fun h=>?_⟩ rfl rfl
  ·have h1:=hp0 h.2;rw[h.1]at h1;by_cases h2:p (tgt e) u=0
   ·exfalso
    generalize hx:src e=x at h1
    generalize hy:t.1*σ e=y at h1
    cases h1 with
    | nil=>exact(hne e t.1 _).2 hy
    | cons e' _ q h3 =>
     by_cases h4:e=e'
     ·subst h4;rw[hp h3]at h2;exact h0 _ _ _ h3 h2
     ·exact hc e e' h4 hx _ _ h3 _ hy
   ·have h3:=RP.cons e _ _ (hp0 h2);have h4:=RP.uniq ht ha h1 h3;exact⟨(hcr _ _ _ h4 (by rw[←h.1];exact h.2)).symm,h2⟩
  ·have h1:=RP.cons e _ _ (hp0 h.2);rw[hp h1,h.1];rw[h.1]at h1;exact⟨rfl,h0 _ _ _ h1⟩
 ·refine congrFun (congrArg DFunLike.coe (B.ext (f₁:=κ (p u (tgt e)) ∘ₗ Q6 K
   (b (σ e))) (f₂:=κ (p u (src e))) fun t=>?_)) a
  rw[QN,LinearMap.mulLeft_apply,hB,hbm,hκ,hκ];refine if_congr ⟨fun h=>?_,fun h=>?_⟩ rfl rfl
  ·have h1:=hp0 h.2;rw[h.1]at h1;by_cases h2:p u (src e)=0
   ·exfalso;rcases RP.last hl hr h1 with⟨_,h3⟩|⟨e',q,h3,h4,h5⟩
    ·exact(hne e t.1 _).1 h3
    ·by_cases h6:e=e'
     ·subst h6;rw[hp h4]at h2;exact h0 _ _ _ h4 h2
     ·exact hc' e e' h6 h3.symm _ _ h4 _ h5
   ·have h3:=RP.snoc hl hr (hp0 h2) e rfl;have h4:=RP.uniq ht ha h1 h3;exact⟨(hcl _ _ _ h4 (by rw[←h.1];exact h.2)).symm,h2⟩
  ·have h1:=RP.snoc hl hr (hp0 h.2) e rfl;rw[hp h1,h.1];rw[h.1]at h1;exact⟨rfl,h0 _ _ _ h1⟩
 ·by_contra h1;refine h ?_;have h2:p u w=0:=dif_neg h1;refine B.ext fun t=>?_;rw[hB,hκ,h2];simp
 ·have h1:p u u=ε u:=hp (RP.nil u);have h2:ε u≠0:=h0 _ _ _ (RP.nil u);have h3:κ (ε u) ∘ₗ Q6 K (b (ε u))=κ (ε u):=by
   refine B.ext fun t=>?_;rw[QN,LinearMap.mulLeft_apply,hB,hbm,hκ,hκ];refine if_congr ⟨fun h=>⟨?_,h2⟩,fun h=>⟨?_,h2⟩⟩ rfl rfl
   ·exact hcl (ε u) _ _ ((hε u).trans h.1) (by rw[hε];exact h2)
   ·rw[←h.1,hε]
  have h4:=congrFun (congrArg DFunLike.coe h3) 1;rw[QN,LinearMap.mulLeft_apply,mul_one,hκ,if_pos ⟨rfl,h2⟩]at h4;simp only[h1,←h4];exact one_ne_zero
end RayPath
section StarRay
variable {m k:ℕ}{len:Fin k→ ℕ}
def Y8 (att:Fin k→ Fin (m+1)):YK m k→ YK m k→ ℕ
 | .inl t,.inl t'=>(t.val - t'.val)+(t'.val - t.val)
 | .inl t,.inr p=>(t.val - (att p.1).val)+((att p.1).val - t.val)+p.2+1
 | .inr p,.inl t=>(t.val - (att p.1).val)+((att p.1).val - t.val)+p.2+1
 | .inr p,.inr p'=>if p.1=p'.1 then (p.2 - p'.2)+(p'.2 - p.2) else
   ((att p.1).val - (att p'.1).val)+((att p'.1).val - (att p.1).val)+p.2+p'.2+2
theorem UN (att:Fin k→ Fin (m+1))(u:YK m k):Y8 att u u=0:=by
 rcases u with t|p <;> simp[Y8]
theorem UO (att:Fin k→ Fin (m+1))(e:YP m k len)(u:YK m k) :
  Y8 att (YM att e) u=Y8 att (YJ e) u+1 ∨
   Y8 att (YJ e) u=Y8 att (YM att e) u+1:=by
 rcases e with t|⟨⟨i,_|r⟩,h⟩ <;> rcases u with t'|⟨i',r'⟩ <;>simp only[YM,YJ,Y8,Fin.val_succ,Fin.val_castSucc] <;> grind
theorem UP (att:Fin k→ Fin (m+1))(e e':YP m k len)(u:YK m k)
  (h:YM att e=YM att e')(h1:Y8 att (YJ e) u+1=Y8 att (YM att e) u)
  (h2:Y8 att (YJ e') u+1=Y8 att (YM att e') u):e=e':=by
 rcases e with t|⟨⟨i,_|r⟩,h⟩ <;> rcases e' with t₁|⟨⟨i₁,_|r₁⟩,h'⟩ <;>rcases u with t'|⟨i',r'⟩ <;>simp only[YM,YJ,Y8,Fin.val_succ,Fin.val_castSucc,Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff,Prod.mk.injEq,reduceCtorEq,Subtype.mk.injEq]at*<;> grind
theorem UQ (att:Fin k→ Fin (m+1))(e e':YP m k len)(u:YK m k)
  (h:(YJ e:YK m k)=YJ e')
  (h1:Y8 att (YM att e) u+1=Y8 att (YJ e) u)
  (h2:Y8 att (YM att e') u+1=Y8 att (YJ e') u):e=e':=by
 rcases e with t|⟨⟨i,r⟩,h⟩ <;> rcases e' with t₁|⟨⟨i₁,r₁⟩,h'⟩ <;>simp only[YJ,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,reduceCtorEq]at h
 ·rw[Fin.succ_inj.1 h]
 ·obtain⟨rfl,rfl⟩:=h;rfl
theorem NI (att:Fin k→ Fin (m+1))(e e':YP m k len)(u:YK m k)
  (h:YM att e=YJ e')(h1:Y8 att (YJ e) u+1=Y8 att (YM att e) u)
  (h2:Y8 att (YM att e') u+1=Y8 att (YJ e') u):False:=by
 rcases e with t|⟨⟨i,_|r⟩,h⟩ <;> rcases e' with t₁|⟨⟨i₁,_|r₁⟩,h'⟩ <;>rcases u with t'|⟨i',r'⟩ <;>simp only[YM,YJ,Y8,Fin.val_succ,Fin.val_castSucc,Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff,Prod.mk.injEq,reduceCtorEq]at*<;> grind
section
variable {P:Type} [SemigroupWithZero P]{att:Fin k→ Fin (m+1)}{oc:Fin m→ Bool}
 {o:Fin k→ ℕ→ Bool}{σ:YP m k len→ P}{ε:YK m k→ P}
theorem N9 {x u:YK m k}{p:P}(h:RP (YC att oc o) (YB att oc o) σ ε x u p) :
  ∀e:YP m k len,YB att oc o e=x → Y8 att (YB att oc o e) u+1=Y8 att (YC att oc o e) u:=by
 induction h with
 | nil u =>
  rintro e rfl;have h1:=UO att e (YB att oc o e);have h2:=UN att (YB att oc o e)
  cases ho:YG oc o e <;> simp only[YB,YC,ho,if_true,Bool.false_eq_true,if_false]at h1 h2 ⊢ <;> omega
 | cons e₂ u p _ ih =>
  intro e he;have h1:=UO att e u;have h2:=ih e₂ rfl;by_contra h3
  cases ho:YG oc o e <;> cases ho₂:YG oc o e₂ <;> simp only[YB,YC,ho,ho₂,if_true,Bool.false_eq_true,if_false]at h1 h2 h3 he
  ·exact NI att e₂ e u he.symm h2 (by omega)
  ·obtain rfl:=UQ att e e₂ u he (by omega) h2
   rw[ho]at ho₂;exact Bool.noConfusion ho₂
  ·obtain rfl:=UP att e e₂ u he (by omega) h2
   rw[ho]at ho₂;exact Bool.noConfusion ho₂
  ·exact NI att e e₂ u he (by omega) h2
theorem ZQ (e e':YP m k len)(u:YK m k)(p p':P)
  (he:YC att oc o e=YC att oc o e')
  (h:RP (YC att oc o) (YB att oc o) σ ε (YB att oc o e) u p)
  (h':RP (YC att oc o) (YB att oc o) σ ε (YB att oc o e') u p'):e=e':=by
 have h1:=N9 h e rfl;have h2:=N9 h' e' rfl
 cases ho:YG oc o e <;> cases ho₂:YG oc o e' <;> simp only[YB,YC,ho,ho₂,if_true,Bool.false_eq_true,if_false]at h1 h2 he
 ·exact UP att e e' u he h1 h2
 ·exact(NI att e e' u he h1 h2).elim
 ·exact(NI att e' e u he.symm h2 h1).elim
 ·exact UQ att e e' u he h1 h2
theorem ZR (e:YP m k len)(u:YK m k)(p:P)
  (h:RP (YC att oc o) (YB att oc o) σ ε (YB att oc o e) u p) :
  u≠YC att oc o e:=by
 rintro rfl;have h1:=N9 h e rfl;rw[UN]at h1;omega
theorem ZS {x u:YK m k}{p:P}(h:RP (YC att oc o) (YB att oc o) σ ε x u p) :
  ∀i r,x=.inr (i,r)→ o i r=false→ ∃r',r≤ r'∧u=.inr (i,r'):=by
 induction h with
 | nil u=>exact fun i r h _=>⟨r,le_rfl,h⟩
 | cons e u p _ ih =>
  intro i r he ho;rcases e with t|⟨⟨i',r₁⟩,hr⟩
  ·cases h2:oc t <;> simp[YC,YG,h2,YM,YJ]at he
  ·cases h2:o i' r₁
   ·cases r₁ with
    | zero=>simp[YC,YG,h2,YM]at he
    | succ r₁ =>
     simp only[YC,YG,h2,YM,Bool.false_eq_true,if_false,Sum.inr.injEq,Prod.mk.injEq]at he;obtain⟨rfl,rfl⟩:=he;obtain⟨r',h3,h4⟩:=ih i' (r₁+1) (by simp[YB,YG,h2,YJ]) h2
     exact⟨r',by omega,h4⟩
   ·simp only[YC,YG,h2,YJ,if_true,Sum.inr.injEq,Prod.mk.injEq]at he;obtain⟨rfl,rfl⟩:=he;rw[ho]at h2;exact Bool.noConfusion h2
theorem XR {x u:YK m k}{p:P}(h:RP (YC att oc o) (YB att oc o) σ ε x u p) :
  ∀i r,u=.inr (i,r)→ o i r=true→ ∃r',r≤ r'∧x=.inr (i,r')∧o i r'=true:=by
 induction h with
 | nil u=>exact fun i r h ho=>⟨r,le_rfl,h,ho⟩
 | cons e u p _ ih =>
  intro i r hu ho;obtain⟨r',h3,he,h4⟩:=ih i r hu ho;rcases e with t|⟨⟨i',r₁⟩,hr⟩
  ·cases h2:oc t <;> simp[YB,YG,h2,YM,YJ]at he
  ·cases h2:o i' r₁
   ·simp only[YB,YG,h2,YJ,Bool.false_eq_true,if_false,Sum.inr.injEq,Prod.mk.injEq]at he;obtain⟨rfl,rfl⟩:=he;rw[h4]at h2;exact Bool.noConfusion h2
   ·cases r₁ with
    | zero=>simp[YB,YG,h2,YM]at he
    | succ r₁ =>
     simp only[YB,YG,h2,YM,if_true,Sum.inr.injEq,Prod.mk.injEq]at he;obtain⟨rfl,rfl⟩:=he;exact⟨r₁+1,by omega,by simp[YC,YG,h2,YJ],h2⟩
end
structure K9 {P:Type} [SemigroupWithZero P](att:Fin k→ Fin (m+1))(oc:Fin m→ Bool)
  (o:Fin k→ ℕ→ Bool)(σ:YP m k len→ P)(ε:YK m k→ P):Prop where
 left:∀e,ε (YB att oc o e)*σ e=σ e
 right:∀e,σ e*ε (YC att oc o e)=σ e
 idem:∀u,ε u*ε u=ε u
 ne:∀e t u,σ e*t≠ε u∧t*σ e≠ε u
 path:∀u w p,RP (YC att oc o) (YB att oc o) σ ε u w p→ p≠0
 start:∀e e',e≠e'→ YC att oc o e=YC att oc o e'→ ∀u p,RP (YC att oc o) (YB att oc o) σ ε (YB att oc o e') u p→ ∀t,t*σ e≠p*σ e'
 fin:∀e e',e≠e'→ YB att oc o e=YB att oc o e'→ ∀u p,RP (YC att oc o) (YB att oc o) σ ε u (YC att oc o e') p→ ∀t,σ e*t≠σ e'*p
variable {K A P:Type} [Field K][Ring A][Algebra K A][SemigroupWithZero P]{b:P→ A}
 {att:Fin k→ Fin (m+1)}{oc:Fin m→ Bool}
 {o:Fin k→ ℕ→ Bool}{σ:YP m k len→ P}{ε:YK m k→ P}
theorem K9.pi (hb:KD K b)(h:K9 att oc o σ ε) :
  ∃π:YK m k→ YK m k→ A →ₗ[K] K,(∀e u a,π (YC att oc o e) u (a*b (σ e))=π (YB att oc o e) u a) ∧(∀e u a,π u (YB att oc o e) (b (σ e)*a)=π u (YC att oc o e) a) ∧(∀i r,r < len i→ o i r=false→ ∀u,π (.inr (i,r)) u≠0 → ∃r',r≤ r'∧u=.inr (i,r')) ∧(∀i r,r < len i→ o i r=true→ ∀u,π u (.inr (i,r))≠0 → ∃r',r≤ r'∧u=.inr (i,r'))∧π (.inl 0) (.inl 0) 1≠0:=by
 obtain⟨π,h1,h2,h3,h4⟩:=ZP b hb.mul hb.zero hb.li hb.sp hb.cl hb.cr h.left h.right h.idem
  h.ne ZQ ZR h.path h.start h.fin
 refine⟨π,h1,h2,fun i r _ ho u hu=>?_,fun i r _ ho u hu=>?_,h4 _⟩
 ·obtain⟨p,hp⟩:=h3 _ _ hu;exact ZS hp i r rfl ho
 ·obtain⟨p,hp⟩:=h3 _ _ hu;obtain⟨r',h5,h6,_⟩:=XR hp i r rfl ho;exact⟨r',h5,h6⟩
variable [Infinite K][FiniteDimensional K A]
theorem UR (hrep:RepFinite A)(hb:KD K b){att:Fin 4→ Fin (m+1)}
  {o:Fin 4→ ℕ→ Bool}{σ:YP m 4 (fun _=>1)→ P}{ε:YK m 4→ P}
  (h:K9 att oc o σ ε):False:=by
 obtain⟨π,h1,h2,h3,h4,h5⟩:=h.pi hb;exact WC hrep att oc o _ π h1 h2 h3 h4 h5
theorem XS (hrep:RepFinite A)(hb:KD K b){o:Fin 3→ ℕ→ Bool}
  {σ:YP 0 3 (fun _=>2)→ P}{ε:YK 0 3→ P}
  (h:K9 (fun _=>0) Fin.elim0 o σ ε):False:=by
 obtain⟨π,h1,h2,h3,h4,h5⟩:=h.pi hb;exact VY hrep o _ π h1 h2 h3 h4 h5
theorem XT (hrep:RepFinite A)(hb:KD K b){o:Fin 3→ ℕ→ Bool}
  {σ:YP 0 3 ![3,3,1]→ P}{ε:YK 0 3→ P}
  (h:K9 (fun _=>0) Fin.elim0 o σ ε):False:=by
 obtain⟨π,h1,h2,h3,h4,h5⟩:=h.pi hb;exact VZ hrep o _ π h1 h2 h3 h4 h5
end StarRay
section ClDiag
variable {P I Ar:Type} [SemigroupWithZero P]
structure Cl (src tgt:Ar→ I)(σ:Ar→ P)(ε:I→ P):Prop where
 left:∀e,ε (tgt e)*σ e=σ e
 right:∀e,σ e*ε (src e)=σ e
 idem:∀u,ε u*ε u=ε u
 ne:∀e t u,σ e*t≠ε u∧t*σ e≠ε u
 path:∀u w p,RP src tgt σ ε u w p→ p≠0
 start:∀e e',e≠e'→ src e=src e'→ ∀u p,RP src tgt σ ε (tgt e') u p→ ∀t,t*σ e≠p*σ e'
 fin:∀e e',e≠e'→ tgt e=tgt e'→ ∀u p,RP src tgt σ ε u (src e') p→ ∀t,σ e*t≠σ e'*p
theorem Cl.unop {src tgt:Ar→ I}{σ:Ar→ Pᵐᵒᵖ}{ε:I→ Pᵐᵒᵖ}(h:Cl src tgt σ ε) :
  Cl tgt src (fun e=>(σ e).unop) (fun u=>(ε u).unop):=by
 have hl:∀e,ε (tgt e)*σ e=σ e:=h.left;have hr:∀e,σ e*ε (src e)=σ e:=h.right;have key:∀{u w:I} {p:P},RP tgt src (fun e=>(σ e).unop) (fun u=>(ε u).unop) u w p → RP src tgt σ ε w u (QX p):=by
  intro u w p hp
  induction hp with
  | nil u=>exact RP.nil u
  | cons e u p _ ih=>exact RP.snoc hl hr ih e rfl
 refine⟨fun e=>congrArg QY (hr e),fun e=>congrArg QY (hl e),fun u=>congrArg QY (h.idem u),fun e t u=>⟨fun h1=>?_,fun h1=>?_⟩,fun u w p hp h0=>h.path _ _ _ (key hp) (congrArg QX h0),fun e e' hee he u p hp t h1=>?_,fun e e' hee he u p hp t h1=>?_⟩
 ·exact(h.ne e (QX t) u).2 (QE h1)
 ·exact(h.ne e (QX t) u).1 (QE h1)
 ·exact h.fin e e' hee he u _ (key hp) (QX t) (QE h1)
 ·exact h.start e e' hee he u _ (key hp) (QX t) (QE h1)
theorem Cl.tree {m k:ℕ}{len:Fin k→ ℕ}{att:Fin k→ Fin (m+1)}{oc:Fin m→ Bool}
  {o:Fin k→ ℕ→ Bool}{src tgt:Ar→ I}{σ:Ar→ P}{ε:I→ P}(h:Cl src tgt σ ε)
  (φ:YK m k→ I)(ψ:YP m k len→ Ar)(hψ:Function.Injective ψ)
  (hs:∀e,φ (YC att oc o e)=src (ψ e))(ht:∀e,φ (YB att oc o e)=tgt (ψ e)) :
  K9 att oc o (fun e=>σ (ψ e)) (fun u=>ε (φ u)):=by
 have key:∀{u w:YK m k} {p:P},RP (YC att oc o) (YB att oc o) (fun e=>σ (ψ e))
   (fun u=>ε (φ u)) u w p→ RP src tgt σ ε (φ u) (φ w) p:=by
  intro u w p hp
  induction hp with
  | nil u=>exact RP.nil _
  | cons e u p _ ih =>
   rw[ht]at ih;rw[hs];exact RP.cons _ _ _ ih
 refine⟨fun e=>?_,fun e=>?_,fun u=>h.idem _,fun e t u=>h.ne _ _ _,fun u w p hp=>h.path _ _ _ (key hp),fun e e' hee he u p hp=>?_,fun e e' hee he u p hp=>?_⟩
 ·rw[ht];exact h.left _
 ·rw[hs];exact h.right _
 ·have:=key hp
  rw[ht]at this;exact h.start _ _ (hψ.ne hee) (by rw[←hs,←hs,he]) _ _ this
 ·have:=key hp
  rw[hs]at this;exact h.fin _ _ (hψ.ne hee) (by rw[←ht,←ht,he]) _ _ this
def KY {M:ℕ}(near:Fin M→ Fin (M+1))(o:Fin M→ Bool)(e:Fin M):Fin (M+1) :=if o e then e.succ else near e
def KZ {M:ℕ}(near:Fin M→ Fin (M+1))(o:Fin M→ Bool)(e:Fin M):Fin (M+1) :=if o e then near e else e.succ
def KN (P:Type) [SemigroupWithZero P]{M:ℕ}(near:Fin M→ Fin (M+1)):Prop :=∀(o:Fin M→ Bool) (σ:Fin M→ P) (ε:Fin (M+1)→ P),Cl (KY near o) (KZ near o) σ ε→ False
theorem KN.op {M:ℕ}{near:Fin M→ Fin (M+1)}(h:KN P near):KN Pᵐᵒᵖ near:=by
 intro o σ ε hc
 have:=hc.unop
 refine h (fun e=>!o e) (fun e=>(σ e).unop) (fun u=>(ε u).unop) ?_;convert this using 1
 ·funext e;cases ho:o e <;> simp[KY,KZ,ho]
 ·funext e;cases ho:o e <;> simp[KY,KZ,ho]
structure NoT (P:Type) [SemigroupWithZero P]:Prop where
 D4:KN P (M:=4) ![0,0,0,0]
 D5:KN P (M:=5) ![0,0,5,5,0]
 E6:KN P (M:=6) ![0,1,0,3,0,5]
 E7:KN P (M:=7) ![0,1,2,0,4,5,0]
theorem NoT.op (h:NoT P):NoT Pᵐᵒᵖ:=⟨h.D4.op,h.D5.op,h.E6.op,h.E7.op⟩
def ZT : YK 0 4 → Fin 5 := fun | .inl _ => 0 | .inr p => Fin.ofNat 5 ((![0, 1, 2, 3] : Fin 4 → ℕ) p.1 + p.2 + 1)
def ZU : YK 1 4 → Fin 6 := fun | .inl t => (![0, 5] : Fin 2 → Fin 6) t | .inr p => Fin.ofNat 6 ((![0, 1, 2, 3] : Fin 4 → ℕ) p.1 + p.2 + 1)
def ZV : YK 0 3 → Fin 7 := fun | .inl _ => 0 | .inr p => Fin.ofNat 7 ((![0, 2, 4] : Fin 3 → ℕ) p.1 + p.2 + 1)
def ZW : YK 0 3 → Fin 8 := fun | .inl _ => 0 | .inr p => Fin.ofNat 8 ((![0, 3, 6] : Fin 3 → ℕ) p.1 + p.2 + 1)
theorem LR {m k:ℕ}{len:Fin k→ ℕ}{att:Fin k→ Fin (m+1)}{oc:Fin m→ Bool}
  {o':Fin k→ ℕ→ Bool}{M:ℕ}{near:Fin M→ Fin (M+1)}{o:Fin M→ Bool}
  (φ:YK m k→ Fin (M+1))(e:YP m k len)(a:Fin M)(h:YG oc o' e=o a)
  (h1:φ (YJ e)=a.succ)(h2:φ (YM att e)=near a) :
  φ (YC att oc o' e)=KY near o a:=by
 unfold YC KY;rw[h]
 cases o a <;> simp[h1,h2]
theorem LT {m k:ℕ}{len:Fin k→ ℕ}{att:Fin k→ Fin (m+1)}{oc:Fin m→ Bool}
  {o':Fin k→ ℕ→ Bool}{M:ℕ}{near:Fin M→ Fin (M+1)}{o:Fin M→ Bool}
  (φ:YK m k→ Fin (M+1))(e:YP m k len)(a:Fin M)(h:YG oc o' e=o a)
  (h1:φ (YJ e)=a.succ)(h2:φ (YM att e)=near a) :
  φ (YB att oc o' e)=KZ near o a:=by
 unfold YB KZ;rw[h]
 cases o a <;> simp[h1,h2]
theorem KC (i:Fin 4)(r:ℕ)(hr:r < 1) :
  (i=0∧r=0)∨(i=1∧r=0)∨(i=2∧r=0)∨(i=3∧r=0):=by
 fin_cases i <;> simp <;> omega
theorem NJ (i:Fin 3)(r:ℕ)(hr:r < 2) :
  (i=0∧r=0)∨(i=0∧r=1)∨(i=1∧r=0)∨(i=1∧r=1)∨(i=2∧r=0)∨(i=2∧r=1):=by
 fin_cases i <;> simp <;> omega
theorem NK (i:Fin 3)(r:ℕ)(hr:r < (![3,3,1]:Fin 3→ ℕ) i) :
  (i=0∧r=0)∨(i=0∧r=1)∨(i=0∧r=2)∨(i=1∧r=0)∨(i=1∧r=1)∨(i=1∧r=2)∨(i=2∧r=0):=by
 fin_cases i <;> simp at hr ⊢ <;> omega
variable {K A:Type} [Field K][Ring A][Algebra K A]{b:P→ A} [Infinite K][FiniteDimensional K A]
theorem XU (hrep : RepFinite A) (hb : KD K b) : NoT P := by
  constructor
  · intro o σ ε h
    refine UR hrep hb (m := 0) (att := fun _ => 0) (oc := Fin.elim0) (o := fun i r => o (Fin.ofNat 4 ((![0, 1, 2, 3] : Fin 4 → ℕ) i + r)))
      (h.tree ZT
        (fun | .inl t => t.elim0 | .inr p => Fin.ofNat 4 ((![0, 1, 2, 3] : Fin 4 → ℕ) p.1.1 + p.1.2)) ?_ ?_ ?_)
    · rintro (t | ⟨⟨i, r⟩, hr⟩) (t' | ⟨⟨i', r'⟩, hr'⟩) hh
      · exact t.elim0
      · exact t.elim0
      · exact t'.elim0
      · rcases KC i r hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>rcases KC i' r' hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | exact absurd (congrArg Fin.val hh) (Nat.ne_of_beq_eq_false rfl)
    · rintro (t | ⟨⟨i, r⟩, hr⟩)
      · exact t.elim0
      · rcases KC i r hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>(refine LR _ _ _ ?_ ?_ ?_ <;> rfl)
    · rintro (t | ⟨⟨i, r⟩, hr⟩)
      · exact t.elim0
      · rcases KC i r hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>(refine LT _ _ _ ?_ ?_ ?_ <;> rfl)
  · intro o σ ε h
    refine UR hrep hb (m := 1) (att := ![0, 0, 1, 1]) (oc := fun _ => o 4) (o := fun i r => o (Fin.ofNat 5 ((![0, 1, 2, 3] : Fin 4 → ℕ) i + r)))
      (h.tree ZU
        (fun | .inl _ => 4 | .inr p => Fin.ofNat 5 ((![0, 1, 2, 3] : Fin 4 → ℕ) p.1.1 + p.1.2)) ?_ ?_ ?_)
    · rintro (t | ⟨⟨i, r⟩, hr⟩) (t' | ⟨⟨i', r'⟩, hr'⟩) hh
      · exact congrArg Sum.inl (Subsingleton.elim _ _)
      · exfalso; rcases KC i' r' hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>exact absurd (congrArg Fin.val hh) (Nat.ne_of_beq_eq_false rfl)
      · exfalso; rcases KC i r hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>exact absurd (congrArg Fin.val hh) (Nat.ne_of_beq_eq_false rfl)
      · rcases KC i r hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>rcases KC i' r' hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | exact absurd (congrArg Fin.val hh) (Nat.ne_of_beq_eq_false rfl)
    · rintro (t | ⟨⟨i, r⟩, hr⟩)
      · obtain rfl : t = 0 := Subsingleton.elim _ _; (refine LR _ _ _ ?_ ?_ ?_ <;> rfl)
      · rcases KC i r hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>(refine LR _ _ _ ?_ ?_ ?_ <;> rfl)
    · rintro (t | ⟨⟨i, r⟩, hr⟩)
      · obtain rfl : t = 0 := Subsingleton.elim _ _; (refine LT _ _ _ ?_ ?_ ?_ <;> rfl)
      · rcases KC i r hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>(refine LT _ _ _ ?_ ?_ ?_ <;> rfl)
  · intro o σ ε h
    refine XS hrep hb (o := fun i r => o (Fin.ofNat 6 ((![0, 2, 4] : Fin 3 → ℕ) i + r)))
      (h.tree ZV
        (fun | .inl t => t.elim0 | .inr p => Fin.ofNat 6 ((![0, 2, 4] : Fin 3 → ℕ) p.1.1 + p.1.2)) ?_ ?_ ?_)
    · rintro (t | ⟨⟨i, r⟩, hr⟩) (t' | ⟨⟨i', r'⟩, hr'⟩) hh
      · exact t.elim0
      · exact t.elim0
      · exact t'.elim0
      · rcases NJ i r hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>rcases NJ i' r' hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | exact absurd (congrArg Fin.val hh) (Nat.ne_of_beq_eq_false rfl)
    · rintro (t | ⟨⟨i, r⟩, hr⟩)
      · exact t.elim0
      · rcases NJ i r hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>(refine LR _ _ _ ?_ ?_ ?_ <;> rfl)
    · rintro (t | ⟨⟨i, r⟩, hr⟩)
      · exact t.elim0
      · rcases NJ i r hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>(refine LT _ _ _ ?_ ?_ ?_ <;> rfl)
  · intro o σ ε h
    refine XT hrep hb (o := fun i r => o (Fin.ofNat 7 ((![0, 3, 6] : Fin 3 → ℕ) i + r)))
      (h.tree ZW
        (fun | .inl t => t.elim0 | .inr p => Fin.ofNat 7 ((![0, 3, 6] : Fin 3 → ℕ) p.1.1 + p.1.2)) ?_ ?_ ?_)
    · rintro (t | ⟨⟨i, r⟩, hr⟩) (t' | ⟨⟨i', r'⟩, hr'⟩) hh
      · exact t.elim0
      · exact t.elim0
      · exact t'.elim0
      · rcases NK i r hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>rcases NK i' r' hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | exact absurd (congrArg Fin.val hh) (Nat.ne_of_beq_eq_false rfl)
    · rintro (t | ⟨⟨i, r⟩, hr⟩)
      · exact t.elim0
      · rcases NK i r hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>(refine LR _ _ _ ?_ ?_ ?_ <;> rfl)
    · rintro (t | ⟨⟨i, r⟩, hr⟩)
      · exact t.elim0
      · rcases NK i r hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>(refine LT _ _ _ ?_ ?_ ?_ <;> rfl)
end ClDiag
namespace Ray
section RayDiag
variable {S:Type} [SemigroupWithZero S]
noncomputable def cod (R:Ray S)(a:S):S:=by
 classical exact if h:a≠0 then (R.Y9 h).choose else 0
noncomputable def dom (R:Ray S)(a:S):S:=by
 classical exact if h:a≠0 then (R.Y3 h).choose else 0
variable (R:Ray S)
theorem JO {a:S}(h:a≠0):¬R.N (R.cod a)∧R.cod a*a=a:=by
 unfold cod;rw[dif_pos h];exact(R.Y9 h).choose_spec
theorem JN {a:S}(h:a≠0):¬R.N (R.dom a)∧a*R.dom a=a:=by
 unfold dom;rw[dif_pos h];exact(R.Y3 h).choose_spec
theorem id_eq {e f a:S}(he:¬R.N e)(hf:¬R.N f)(h1:e*a=a)(h2:f*a=a)
  (h:a≠0):e=f:=by
 have h3:e*f≠0:=fun h0=>h (by rw[←h1,←h2,←QA,h0,zero_mul])
 rw[←R.mul_id hf h3,R.id_mul he h3]
theorem PA {e f a:S}(he:¬R.N e)(hf:¬R.N f)(h1:a*e=a)(h2:a*f=a)
  (h:a≠0):e=f:=by
 have h3:e*f≠0:=fun h0=>h (by rw[←h2,←h1,QA,h0,mul_zero])
 rw[←R.mul_id hf h3,R.id_mul he h3]
theorem dc {a b:S}(h:a*b≠0):R.dom a=R.cod b:=by
 have ha:=QB h;have hb:=QC h;refine R.id_eq (a:=b) (R.JN ha).1 (R.JO hb).1 ?_ (R.JO hb).2 hb;refine R.id_mul (R.JN ha).1 fun h0=>h ?_;rw[←(R.JN ha).2,QA,h0,mul_zero]
theorem T6 {a b:S}(ha:a≠0)(hb:b≠0)(h:Cdm R a b):R.cod a=R.cod b:=by
 obtain⟨e,he,h1,h2⟩:=h;rw[R.id_eq (R.JO ha).1 he (R.JO ha).2 h1 ha,R.id_eq (R.JO hb).1 he (R.JO hb).2 h2 hb]
theorem T7 {a b:S}(ha:a≠0)(hb:b≠0)(h:Dmn R a b):R.dom a=R.dom b:=by
 obtain⟨e,he,h1,h2⟩:=h;rw[R.PA (R.JN ha).1 he (R.JN ha).2 h1 ha,R.PA (R.JN hb).1 he (R.JN hb).2 h2 hb]
theorem QAA {a b:S}(ha:a≠0)(hb:b≠0)(h:R.cod a=R.cod b)(h1:¬LD a b):R.N a:=by
 by_contra hn;refine h1 ⟨b,?_⟩;have h2:R.cod a*a=R.cod a:=R.mul_id hn (by rw[(R.JO ha).2];exact ha)
 rw[(R.JO ha).2]at h2;rw[h2,h];exact(R.JO hb).2.symm
theorem QAB {a b:S}(ha:a≠0)(hb:b≠0)(h:R.dom a=R.dom b)(h1:¬RD a b):R.N a:=by
 by_contra hn;refine h1 ⟨b,?_⟩;have h2:a*R.dom a=R.dom a:=R.id_mul hn (by rw[(R.JN ha).2];exact ha)
 rw[(R.JN ha).2]at h2;rw[h2,h];exact(R.JN hb).2.symm
theorem WX {a b:S}(h:a*b≠0):R.cod (a*b)=R.cod a:=by
 have ha:=QB h;exact R.id_eq (R.JO h).1 (R.JO ha).1 (R.JO h).2
  (by rw[←QA,(R.JO ha).2]) h
theorem WY {a b:S}(h:a*b≠0):R.dom (a*b)=R.dom b:=by
 have hb:=QC h;exact R.PA (R.JN h).1 (R.JN hb).1 (R.JN h).2
  (by rw[QA,(R.JN hb).2]) h
end RayDiag
end Ray
namespace Ray
section RayWords
variable {S:Type} [SemigroupWithZero S]{Ar I:Type}
def ev (σ:Ar→ S):List Ar→ S
 | []=>0
 | [e]=>σ e
 | e :: e' :: l=>ev σ (e' :: l)*σ e
theorem LM {σ:Ar→ S}{e:Ar}{l:List Ar}(h:l≠[]):ev σ (e :: l)=ev σ l*σ e:=by
 cases l with
 | nil=>exact absurd rfl h
 | cons a l=>rfl
theorem K0 {σ:Ar→ S}{l:List Ar}(h:l≠[]) :
  ∀{l':List Ar},l'≠[]→ ev σ (l' ++ l)=ev σ l*ev σ l'
 | [],h'=>absurd rfl h'
 | [e],_=>LM h
 | e :: e' :: l',_=>by rw[List.cons_append,LM (by simp),K0 h (by simp),QA];rfl
def Tw (Z:List (List Ar)):List (List Ar) :=Z.flatMap fun w=>w.tails.flatMap fun t=>t.inits.filter fun l=>!l.isEmpty
theorem LF {Z:List (List Ar)}{l:List Ar}(h:l∈Tw Z):l≠[]:=by
 simp only[Tw,List.mem_flatMap,List.mem_filter]at h;obtain⟨_,_,_,_,_,h⟩:=h;rintro rfl;simp at h
theorem ZX {σ:Ar→ S}{Z:List (List Ar)}(hZ:∀w∈Z,ev σ w≠0){l:List Ar}(h:l∈Tw Z) :
  ev σ l≠0:=by
 have hl:=LF h;simp only[Tw,List.mem_flatMap,List.mem_filter,List.mem_tails,List.mem_inits]at h;obtain⟨w,hw,t,⟨a,rfl⟩,⟨b,rfl⟩,_⟩:=h;have h1:ev σ (l ++ b)≠0:=by
  by_cases ha:a=[]
  ·subst ha;exact hZ _ hw
  ·have:=hZ _ hw
   rw[K0 (by simp[hl]) ha]at this
   exact QB this
 by_cases hb:b=[]
 ·rwa [hb,List.append_nil]at h1
 ·rw[K0 hb hl]at h1;exact QC h1
variable [DecidableEq Ar][DecidableEq I]
def lk (T:List (List Ar))(C D:List (Ar × Ar))(x y:Ar × Bool):Bool :=match x.2,y.2 with
 | true,false=>decide ([x.1,y.1]∈T)
 | false,true=>decide ([y.1,x.1]∈T)
 | true,true=>decide ((x.1,y.1)∈C∨(y.1,x.1)∈C)
 | false,false=>decide ((x.1,y.1)∈D∨(y.1,x.1)∈D)
def cn {M:ℕ}(T:List (List (Fin M)))(C D:List (Fin M × Fin M)) :
  ℕ→ Fin M × Bool→ Fin M × Bool→ Bool
 | 0,x,y=>decide (x=y)
 | n+1,x,y=>decide (x=y) ||
   decide (∃e:Fin M,∃b:Bool,lk T C D x (e,b)=true∧cn T C D n (e,b) y=true)
variable (R:Ray S)
noncomputable def vl (σ:Ar→ S)(x:Ar × Bool):S:=if x.2 then R.cod (σ x.1) else R.dom (σ x.1)
theorem XV {σ:Ar→ S}{l:List Ar}(h:ev σ l≠0){f:Ar}(hf:l.getLast?=some f) :
  R.cod (ev σ l)=R.cod (σ f):=by
 obtain⟨a,rfl⟩:=List.getLast?_eq_some_iff.1 hf;by_cases ha:a=[]
 ·subst ha;rfl
 ·rw[K0 (by simp) ha]at h ⊢
  exact R.WX h
theorem XW {σ:Ar→ S}{l:List Ar}(h:ev σ l≠0){f:Ar}(hf:l.head?=some f) :
  R.dom (ev σ l)=R.dom (σ f):=by
 obtain⟨a,rfl⟩:=List.head?_eq_some_iff.1 hf;by_cases ha:a=[]
 ·subst ha;rfl
 ·rw[LM ha]at h ⊢;exact R.WY h
def Ck {M:ℕ}(src tgt:Fin M→ I)(rf:I→ Fin M × Bool)(Z:List (List (Fin M)))
  (LL RR:List (Fin M × List (Fin M)))(C D:List (Fin M × Fin M))(Ns:List (Fin M)):Prop :=(∀e,[e]∈Tw Z) ∧(∀l∈Tw Z,∀e,(l.head?.map src=some (tgt e)→ e :: l∈Tw Z) ∧(l.getLast?.map tgt=some (src e)→ l ++ [e]∈Tw Z) ∧(l.head?≠some e→ l.head?.map src=some (src e)→ ∃r∈RR,r.1=e∧l <+: r.2) ∧(l.getLast?≠some e→ l.getLast?.map tgt=some (tgt e)→ ∃r∈LL,r.1=e∧l <:+ r.2)) ∧(∀e,cn (Tw Z) C D 4 (rf (src e)) (e,false)=true∧cn (Tw Z) C D 4 (rf (tgt e)) (e,true)=true) ∧∀e,e∈Ns∨(∃r∈LL,r.1=e∧r.2∈Tw Z∧r.2.getLast?.map tgt=some (tgt e)) ∨
  ∃r∈RR,r.1=e∧r.2∈Tw Z∧r.2.head?.map src=some (src e)
instance {M:ℕ} (src tgt:Fin M→ I) (rf:I→ Fin M × Bool) (Z:List (List (Fin M)))
  (LL RR:List (Fin M × List (Fin M)))(C D:List (Fin M × Fin M))(Ns:List (Fin M)) :
  Decidable (Ck src tgt rf Z LL RR C D Ns):=by
 unfold Ck;refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ inferInstance)
 ·infer_instance
 ·refine @List.decidableBAll _ _ (fun l=>?_) _;refine @Nat.decidableForallFin _ _ fun e=>?_;refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ ?_)) <;>infer_instance
theorem ZY {M:ℕ}{src tgt:Fin M→ I}(σ:Fin M→ S){rf:I→ Fin M × Bool}
  {Z:List (List (Fin M))}{LL RR:List (Fin M × List (Fin M))}{C D:List (Fin M × Fin M)}
  {Ns:List (Fin M)}(hI:∀u,∃e,u=src e∨u=tgt e)(hk:Ck src tgt rf Z LL RR C D Ns)
  (hZ:Z.Forall fun w=>ev σ w≠0)(hL:LL.Forall fun r=>¬LD (σ r.1) (ev σ r.2))
  (hR:RR.Forall fun r=>¬RD (σ r.1) (ev σ r.2))(hC:C.Forall fun r=>Cdm R (σ r.1) (σ r.2))
  (hD:D.Forall fun r=>Dmn R (σ r.1) (σ r.2))(hNs:Ns.Forall fun e=>R.N (σ e)) :
  Cl src tgt σ fun u=>R.vl σ (rf u):=by
 rw[List.forall_iff_forall_mem]at hZ hL hR hC hD hNs;obtain⟨k1,k2,k3,k4⟩:=hk;have hz:∀{l},l∈Tw Z→ ev σ l≠0:=fun h=>ZX hZ h;have h0:∀e,σ e≠0:=fun e=>hz (k1 e);have hlk:∀x y,lk (Tw Z) C D x y=true→ R.vl σ x=R.vl σ y:=by
  rintro⟨x,_|_⟩ ⟨y,_|_⟩ h <;> simp only[lk,decide_eq_true_eq]at h <;>simp only[vl,if_true,Bool.false_eq_true,if_false]
  ·rcases h with h|h
   ·exact R.T7 (h0 _) (h0 _) (hD _ h)
   ·exact(R.T7 (h0 _) (h0 _) (hD _ h)).symm
  ·exact R.dc (hz h)
  ·exact(R.dc (hz h)).symm
  ·rcases h with h|h
   ·exact R.T6 (h0 _) (h0 _) (hC _ h)
   ·exact(R.T6 (h0 _) (h0 _) (hC _ h)).symm
 have hcn:∀n x y,cn (Tw Z) C D n x y=true→ R.vl σ x=R.vl σ y:=by
  intro n
  induction n with
  | zero=>intro x y h;rw[of_decide_eq_true h]
  | succ n ih =>
   intro x y h;rcases Bool.or_eq_true_iff.1 h with h|h
   ·rw[of_decide_eq_true h]
   ·obtain⟨e,b,h1,h2⟩:=of_decide_eq_true h;exact(hlk _ _ h1).trans (ih _ _ h2)
 have hs:∀e,R.vl σ (rf (src e))=R.dom (σ e):=fun e=>hcn _ _ _ (k3 e).1;have ht:∀e,R.vl σ (rf (tgt e))=R.cod (σ e):=fun e=>hcn _ _ _ (k3 e).2;have hN:∀e,R.N (σ e):=by
  intro e;rcases k4 e with h|⟨r,h1,rfl,h2,h3⟩|⟨r,h1,rfl,h2,h3⟩
  ·exact hNs e h
  ·obtain⟨f,hf,h4⟩:=Option.map_eq_some_iff.1 h3;exact R.QAA (h0 _) (hz h2) (by rw[R.XV (hz h2) hf,←ht,←ht,h4]) (hL _ h1)
  ·obtain⟨f,hf,h4⟩:=Option.map_eq_some_iff.1 h3;exact R.QAB (h0 _) (hz h2) (by rw[R.XW (hz h2) hf,←hs,←hs,h4]) (hR _ h1)
 have hl:∀e,R.vl σ (rf (tgt e))*σ e=σ e:=fun e=>by rw[ht];exact(R.JO (h0 e)).2
 have hr:∀e,σ e*R.vl σ (rf (src e))=σ e:=fun e=>by rw[hs];exact(R.JN (h0 e)).2
 have hε:∀u,¬R.N (R.vl σ (rf u))∧R.vl σ (rf u)≠0:=by
  intro u;obtain⟨e,rfl|rfl⟩:=hI u
  ·exact⟨by rw[hs];exact(R.JN (h0 e)).1,fun h=>h0 e (by rw[←hr e,h,mul_zero])⟩
  ·exact⟨by rw[ht];exact(R.JO (h0 e)).1,fun h=>h0 e (by rw[←hl e,h,zero_mul])⟩
 have key:∀{u w p},RP src tgt σ (fun u=>R.vl σ (rf u)) u w p→ (u=w∧p=R.vl σ (rf u)) ∨
   ∃l∈Tw Z,p=ev σ l∧l.head?.map src=some u∧l.getLast?.map tgt=some w:=by
  intro u w p h
  induction h with
  | nil u=>exact Or.inl ⟨rfl,rfl⟩
  | cons e u p _ ih =>
   right;rcases ih with⟨h3,h4⟩|⟨l,h3,h4,h5,h6⟩
   ·exact⟨[e],k1 e,by rw[h4];exact hl e,rfl,by simp[h3]⟩
   ·refine⟨e :: l,(k2 l h3 e).1 h5,by rw[h4,LM (LF h3)],rfl,?_⟩
    rw[List.getLast?_cons,←h6];obtain⟨f,hf,-⟩:=Option.map_eq_some_iff.1 h6;simp[hf]
 refine⟨hl,hr,?_,?_,?_,?_,?_⟩
 ·intro u;obtain⟨e,rfl|rfl⟩:=hI u
  ·refine R.id_mul (hε _).1 fun h=>h0 e ?_;rw[←hr e,←hr e,QA,h,mul_zero]
  ·refine R.id_mul (hε _).1 fun h=>h0 e ?_;rw[←hl e,←hl e,←QA,h,zero_mul]
 ·intro e t u;constructor <;> intro h <;> by_cases h3:R.N t
  ·exact(hε u).1 (h▸R.N_mul (hN e) h3 (by rw[h];exact(hε u).2))
  ·rw[R.mul_id h3 (by rw[h];exact(hε u).2)]at h
   exact(hε u).1 (h▸hN e)
  ·exact(hε u).1 (h▸R.N_mul h3 (hN e) (by rw[h];exact(hε u).2))
  ·rw[R.id_mul h3 (by rw[h];exact(hε u).2)]at h
   exact(hε u).1 (h▸hN e)
 ·intro u w p h;rcases key h with⟨_,rfl⟩|⟨l,h3,rfl,_⟩
  ·exact(hε u).2
  ·exact hz h3
 ·intro e e' hee he u p h t h9;obtain⟨l,h3,h4,h5⟩:∃l∈Tw Z,p*σ e'=ev σ l∧l.head?=some e':=by
   rcases key h with⟨_,rfl⟩|⟨l,h3,rfl,h4,_⟩
   ·exact⟨[e'],k1 e',hl e',rfl⟩
   ·exact⟨e' :: l,(k2 l h3 e').1 h4,(LM (LF h3)).symm,rfl⟩
  obtain⟨r,h6,rfl,b,h7⟩:=(k2 l h3 e).2.2.1 (by rw[h5];simpa using hee.symm) (by simp[h5,he])
  refine hR r h6 ?_;rw[←h7];by_cases hb:b=[]
  ·exact⟨t,by rw[hb,List.append_nil,←h4,h9]⟩
  ·exact⟨ev σ b*t,by rw[K0 hb (LF h3),←h4,←h9,QA]⟩
 ·intro e e' hee he u p h t h9;obtain⟨l,h3,h4,h5⟩:∃l∈Tw Z,σ e'*p=ev σ l∧l.getLast?=some e':=by
   rcases key h with⟨h2,rfl⟩|⟨l,h3,rfl,_,h4⟩
   ·exact⟨[e'],k1 e',by rw[h2];exact hr e',rfl⟩
   ·exact⟨l ++ [e'],(k2 l h3 e').2.1 h4,(K0 (l:=[e']) (by simp) (LF h3)).symm,by simp⟩
  obtain⟨r,h6,rfl,b,h7⟩:=(k2 l h3 e).2.2.2 (by rw[h5];simpa using hee.symm) (by simp[h5,he])
  refine hL r h6 ?_;rw[←h7];by_cases hb:b=[]
  ·exact⟨t,by rw[hb,List.nil_append,←h4,h9]⟩
  ·exact⟨t*ev σ b,by rw[K0 (LF h3) hb,←h4,←h9,QA]⟩
def rf {M:ℕ}(o:Fin (M+1)→ Bool)(u:Fin (M+2)):Fin (M+1) × Bool :=Fin.cases (0,o 0) (fun k=>(k,!o k)) u
theorem JZ (R:Ray S){M:ℕ}{near:Fin (M+1)→ Fin (M+2)}{o:Fin (M+1)→ Bool}
  (σ:Fin (M+1)→ S)(hT:KN S near) {Z LL RR C D Ns}
  (hI:∀u,∃e,u=KY near o e∨u=KZ near o e)
  (hk:Ck (KY near o) (KZ near o) (rf o) Z LL RR C D Ns)
  (hZ:Z.Forall fun w=>ev σ w≠0)(hL:LL.Forall fun r=>¬LD (σ r.1) (ev σ r.2))
  (hR:RR.Forall fun r=>¬RD (σ r.1) (ev σ r.2))(hC:C.Forall fun r=>Cdm R (σ r.1) (σ r.2))
  (hD:D.Forall fun r=>Dmn R (σ r.1) (σ r.2))(hNs:Ns.Forall fun e=>R.N (σ e)):False :=hT o σ _ (ZY R σ hI hk hZ hL hR hC hD hNs)
theorem T8 (R:Ray S)(hT:NoT S)(a b c d:S) :
  c*a≠0→ c*b≠0→ d*a≠0→ d*b≠0→ ¬LD a b→ ¬LD b a→ ¬RD c d→ ¬RD d c→ False:=by
 intro h1 h2 h3 h4 h5 h6 h7 h8;exact JZ R (o:=![true,true,false,false]) ![a,b,c,d] hT.D4
  (Z:=[[0,2],[1,2],[0,3],[1,3]])
  (LL:=[(0,[1]),(1,[0])])
  (RR:=[(2,[3]),(3,[2])])
  (C:=[]) (D:=[]) (Ns:=[])
  (by decide) (by decide +kernel) ⟨h1,h2,h3,h4⟩ ⟨h5,h6⟩
  ⟨h7,h8⟩ trivial trivial trivial
theorem XX (R:Ray S)(hT:NoT S)(a b c r:S) :
  R.N r→ r*a≠0→ r*b≠0→ r*c≠0→ ¬LD a b→ ¬LD b a→ ¬LD a c→ ¬LD c a→ ¬LD b c→ ¬LD c b→ False:=by
 intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10;exact JZ R (o:=![true,true,true,false]) ![a,b,c,r] hT.D4
  (Z:=[[0,3],[1,3],[2,3]])
  (LL:=[(0,[1]),(1,[0]),(0,[2]),(2,[0]),(1,[2]),(2,[1])])
  (RR:=[])
  (C:=[]) (D:=[]) (Ns:=[3])
  (by decide) (by decide +kernel) ⟨h2,h3,h4⟩ ⟨h5,h6,h7,h8,h9,h10⟩
  trivial trivial trivial h1
theorem WZ (R:Ray S)(hT:NoT S)(a b θ c d:S) :
  R.N a→ R.N d→ b*a≠0→ d*θ*a≠0→ d*c≠0→ ¬RD b (d*θ)→ ¬RD θ b→ ¬LD c (θ*a)→ ¬LD θ c→ False:=by
 intro h1 h2 h3 h4 h5 h6 h7 h8 h9;exact JZ R (o:=![true,false,true,false,false]) ![a,b,c,d,θ] hT.D5
  (Z:=[[0,1],[0,4,3],[2,3]])
  (LL:=[(2,[0,4]),(4,[2])])
  (RR:=[(1,[4,3]),(4,[1])])
  (C:=[]) (D:=[]) (Ns:=[0,3])
  (by decide) (by decide +kernel) ⟨h3,h4,h5⟩ ⟨h8,h9⟩
  ⟨h6,h7⟩ trivial trivial ⟨h1,h2⟩
theorem XY (R:Ray S)(hT:NoT S)(d p q f m s g:S) :
  R.N d→ d*p*q≠0→ f≠0→ d*m≠0→ s≠0→ g≠0→ Dmn R q f→ Dmn R m s→ Cdm R s g→ ¬RD f (d*p*q)→ ¬RD q f→ ¬LD p m→ ¬LD m (p*q)→ ¬RD m s→ ¬RD s (d*m)→ ¬LD s g→ ¬LD g s→ False:=by
 intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17;exact JZ R (o:=![true,true,false,true,false,true,false]) ![p,q,f,m,s,g,d] hT.E7
  (Z:=[[1,0,6],[2],[3,6],[4],[5]])
  (LL:=[(0,[3]),(3,[1,0]),(4,[5]),(5,[4])])
  (RR:=[(2,[1,0,6]),(1,[2]),(3,[4]),(4,[3,6])])
  (C:=[(4,5)]) (D:=[(1,2),(3,4)]) (Ns:=[6])
  (by decide) (by decide +kernel) ⟨h2,h3,h4,h5,h6⟩ ⟨h12,h13,h16,h17⟩
  ⟨h10,h11,h14,h15⟩ h9 ⟨h7,h8⟩ h1
theorem XZ (R:Ray S)(hT:NoT S)(b a₁ a₂ a₃ c₁ c₂ g:S) :
  R.N a₂→ R.N a₃→ R.N c₁→ R.N c₂→ c₂*c₁*b≠0→ c₂*c₁*a₁*a₂*a₃≠0→ g≠0→ Cdm R c₂ g→ ¬LD b (a₁*a₂*a₃)→ ¬LD a₁ b→ ¬LD g (c₂*c₁*b)→ ¬LD g (c₂*c₁*a₁*a₂*a₃)→ ¬LD c₂ g→ False:=by
 intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13;exact JZ R (o:=![true,true,true,false,false,true,true]) ![a₁,a₂,a₃,c₁,c₂,g,b] hT.E7
  (Z:=[[6,3,4],[2,1,0,3,4],[5]])
  (LL:=[(6,[2,1,0]),(0,[6]),(5,[6,3,4]),(5,[2,1,0,3,4]),(4,[5])])
  (RR:=[])
  (C:=[(4,5)]) (D:=[]) (Ns:=[1,2,3,4])
  (by decide) (by decide +kernel) ⟨h5,h6,h7⟩ ⟨h9,h10,h11,h12,h13⟩
  trivial h8 trivial ⟨h1,h2,h3,h4⟩
theorem X0 (R:Ray S)(hT:NoT S)(a₁ a₂ c₁ c₂ b s:S) :
  R.N a₂→ R.N c₁→ R.N c₂→ R.N s→ c₂*c₁*a₁*a₂≠0→ c₂*c₁*b≠0→ s≠0→ Dmn R b s→ ¬LD b (a₁*a₂)→ ¬LD a₁ b→ ¬RD s (c₂*c₁*b)→ ¬RD b s→ False:=by
 intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12;exact JZ R (o:=![true,true,false,false,true,false]) ![a₁,a₂,c₁,c₂,b,s] hT.E6
  (Z:=[[1,0,2,3],[4,2,3],[5]])
  (LL:=[(4,[1,0]),(0,[4])])
  (RR:=[(5,[4,2,3]),(4,[5])])
  (C:=[]) (D:=[(4,5)]) (Ns:=[1,2,3,5])
  (by decide) (by decide +kernel) ⟨h5,h6,h7⟩ ⟨h9,h10⟩
  ⟨h11,h12⟩ trivial h8 ⟨h1,h2,h3,h4⟩
theorem X3 (R:Ray S)(hT:NoT S)(a b θ c d:S) :
  θ*a≠0→ θ*b≠0→ c≠0→ d≠0→ Cdm R θ c→ Cdm R θ d→ ¬LD a b→ ¬LD b a→ ¬LD c (θ*a)→ ¬LD c (θ*b)→ ¬LD d (θ*a)→ ¬LD d (θ*b)→ ¬LD c d→ ¬LD d c→ ¬LD θ c→ ¬LD θ d→ False:=by
 intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16;exact JZ R (o:=![true,true,true,true,false]) ![a,b,c,d,θ] hT.D5
  (Z:=[[0,4],[1,4],[2],[3]])
  (LL:=[(0,[1]),(1,[0]),(2,[0,4]),(2,[1,4]),(3,[0,4]),(3,[1,4]),(2,[3]),(3,[2]),(4,[2]),(4,[3])])
  (RR:=[])
  (C:=[(4,2),(4,3)]) (D:=[]) (Ns:=[])
  (by decide) (by decide +kernel) ⟨h1,h2,h3,h4⟩ ⟨h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩
  trivial ⟨h5,h6⟩ trivial trivial
theorem WD (R:Ray S)(hT:NoT S)(a b θ c d:S) :
  c*θ*a≠0→ c*θ*b≠0→ d*θ*a≠0→ d*θ*b≠0→ ¬LD a b→ ¬LD b a→ ¬RD c d→ ¬RD d c→ False:=by
 intro h1 h2 h3 h4 h5 h6 h7 h8;by_cases hθ:R.N θ
 swap
 ·have e1:c*θ=c:=R.mul_id hθ (QB h1);have e2:d*θ=d:=R.mul_id hθ (QB h3);rw[e1]at h1 h2;rw[e2]at h3 h4;exact T8 R hT a b c d h1 h2 h3 h4 h5 h6 h7 h8
 exact JZ R (o:=![true,true,false,false,false]) ![a,b,c,d,θ] hT.D5
  (Z:=[[0,4,2],[1,4,2],[0,4,3],[1,4,3]])
  (LL:=[(0,[1]),(1,[0])])
  (RR:=[(2,[3]),(3,[2])])
  (C:=[]) (D:=[]) (Ns:=[4])
  (by decide) (by decide +kernel) ⟨h1,h2,h3,h4⟩ ⟨h5,h6⟩
  ⟨h7,h8⟩ trivial trivial hθ
theorem W0 (R:Ray S)(hT:NoT S)(a b θ c d:S) :
  R.N d→ d*θ*a≠0→ d*θ*b≠0→ d*c≠0→ ¬LD a b→ ¬LD b a→ ¬LD c (θ*a)→ ¬LD c (θ*b)→ ¬LD θ c→ False:=by
 intro h1 h2 h3 h4 h5 h6 h7 h8 h9;exact JZ R (o:=![true,true,true,false,false]) ![a,b,c,d,θ] hT.D5
  (Z:=[[0,4,3],[1,4,3],[2,3]])
  (LL:=[(0,[1]),(1,[0]),(2,[0,4]),(2,[1,4]),(4,[2])])
  (RR:=[])
  (C:=[]) (D:=[]) (Ns:=[3])
  (by decide) (by decide +kernel) ⟨h2,h3,h4⟩ ⟨h5,h6,h7,h8,h9⟩
  trivial trivial trivial h1
theorem X4 (R:Ray S)(hT:NoT S)(b₁ p q b₀ a₁ s g:S) :
  R.N q→ R.N b₀→ b₁≠0→ p*q*b₀≠0→ a₁≠0→ s≠0→ g≠0→ Cdm R b₁ p→ Cdm R p a₁→ Dmn R a₁ s→ Cdm R s g→ ¬LD b₁ (p*q*b₀)→ ¬LD b₁ a₁→ ¬LD p b₁→ ¬LD p a₁→ ¬LD a₁ b₁→ ¬LD a₁ (p*q*b₀)→ ¬RD a₁ s→ ¬RD s a₁→ ¬LD s g→ ¬LD g s→ False:=by
 intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21;exact JZ R (o:=![true,true,true,true,false,true,true]) ![p,q,b₀,a₁,s,g,b₁] hT.E7
  (Z:=[[6],[2,1,0],[3],[4],[5]])
  (LL:=[(6,[2,1,0]),(6,[3]),(0,[6]),(0,[3]),(3,[6]),(3,[2,1,0]),(4,[5]),(5,[4])])
  (RR:=[(3,[4]),(4,[3])])
  (C:=[(6,0),(0,3),(4,5)]) (D:=[(3,4)]) (Ns:=[1,2])
  (by decide) (by decide +kernel) ⟨h3,h4,h5,h6,h7⟩ ⟨h12,h13,h14,h15,h16,h17,h20,h21⟩
  ⟨h18,h19⟩ ⟨h8,h9,h11⟩ h10 ⟨h1,h2⟩
theorem X5 (R:Ray S)(hT:NoT S)(b a₁ a₂ a₃ c₁ c₂ c₃:S) :
  R.N a₂→ R.N a₃→ R.N c₁→ R.N c₂→ R.N c₃→ c₃*c₂*c₁*b≠0→ c₃*c₂*c₁*a₁*a₂*a₃≠0→ ¬LD b (a₁*a₂*a₃)→ ¬LD a₁ b→ False:=by
 intro h1 h2 h3 h4 h5 h6 h7 h8 h9;exact JZ R (o:=![true,true,true,false,false,false,true]) ![a₁,a₂,a₃,c₁,c₂,c₃,b] hT.E7
  (Z:=[[6,3,4,5],[2,1,0,3,4,5]])
  (LL:=[(6,[2,1,0]),(0,[6])])
  (RR:=[])
  (C:=[]) (D:=[]) (Ns:=[1,2,3,4,5])
  (by decide) (by decide +kernel) ⟨h6,h7⟩ ⟨h8,h9⟩
  trivial trivial trivial ⟨h1,h2,h3,h4,h5⟩
theorem ZZ (R:Ray S)(hT:NoT S)(b₁ b₂ a₁ a₂ c₁ c₂:S) :
  R.N b₂→ R.N a₂→ R.N c₁→ R.N c₂→ c₂*c₁*b₁*b₂≠0→ c₂*c₁*a₁*a₂≠0→ ¬LD b₁ (a₁*a₂)→ ¬LD a₁ (b₁*b₂)→ False:=by
 intro h1 h2 h3 h4 h5 h6 h7 h8;exact JZ R (o:=![true,true,true,true,false,false]) ![b₁,b₂,a₁,a₂,c₁,c₂] hT.E6
  (Z:=[[1,0,4,5],[3,2,4,5]])
  (LL:=[(0,[3,2]),(2,[1,0])])
  (RR:=[])
  (C:=[]) (D:=[]) (Ns:=[1,3,4,5])
  (by decide) (by decide +kernel) ⟨h5,h6⟩ ⟨h7,h8⟩
  trivial trivial trivial ⟨h1,h2,h3,h4⟩
end RayWords
end Ray
section RayTrees
variable {K A:Type} [Field K][Ring A][Algebra K A]{n:ℕ}{e:Fin n→ A}
theorem US [Infinite K][FiniteDimensional K A](H:RH K e){g:Submodule K A→ A}(hg:Gen e g)
  (hs:JR H g):NoT (Q_S H):=by
 obtain⟨b,hb⟩:=PN H hg hs;exact XU H.rep hb
end RayTrees
namespace Ray
variable {S:Type} [SemigroupWithZero S]
structure Ex3 (R:Ray S):Prop where
 Sq:∀f g h k m₁ m₂ n₁ n₂,R.N m₂→ R.N n₂→ h*f=k*g→ h*f≠0→ m₂*m₁*f≠0 → k*n₁*n₂≠0→ ¬RD f g→ ¬RD g (m₂*m₁*f)→ ¬RD h (m₂*m₁)→ ¬RD m₁ h → ¬LD h (k*n₁*n₂)→ ¬LD k h→ ¬LD g (n₁*n₂)→ ¬LD n₁ g→ False
 C4:∀a b c d,a≠0→ b≠0→ c≠0→ d≠0→ Cdm R a b→ Dmn R b c→ Cdm R c d→ Dmn R d a → ¬LD a b→ ¬LD b a→ ¬RD b c→ ¬RD c b→ ¬LD c d→ ¬LD d c→ ¬RD d a→ ¬RD a d → False
 C6:∀a b c d e f,a≠0→ b≠0→ c≠0→ d≠0→ e≠0→ f≠0→ Cdm R a b→ Dmn R b c → Cdm R c d→ Dmn R d e→ Cdm R e f→ Dmn R f a→ ¬LD a b→ ¬LD b a→ ¬RD b c→ ¬RD c b → ¬LD c d→ ¬LD d c→ ¬RD d e→ ¬RD e d→ ¬LD e f→ ¬LD f e→ ¬RD f a→ ¬RD a f → False
theorem PY (R:Ray S)(hT:NoT S)(h:Ex3 R):Ex R (fun a=>a≠0) where
 D31:=R.XX hT
 D22:=R.T8 hT
 D5i:=R.X3 hT
 D5ii:=R.WZ hT
 D5iii:=R.WD hT
 D5iv:=R.W0 hT
 E7a:=R.X4 hT
 E7b:=R.X5 hT
 E7c:=R.XY hT
 E6:=R.ZZ hT
 E7d:=R.XZ hT
 E6b:=R.X0 hT
 Sq:=h.Sq
 C4:=h.C4
 C6:=h.C6
theorem W1 {R:Ray S}(h:Ex R.op fun a=>a≠0):Ex R.op fun a=>a.unop≠0:=by
 have h1:(fun a:Sᵐᵒᵖ=>a.unop≠0)=fun a=>a≠0 :=funext fun a=>propext (MulOpposite.unop_ne_zero_iff a);rw[h1];exact h
end Ray
section
variable {K A:Type} [Field K][Ring A][Algebra K A]{n:ℕ}{e:Fin n→ A}
theorem NQ [Infinite K][FiniteDimensional K A](H:RH K e){g:Submodule K A→ A}
  (hg:Gen e g)(hs:JR H g)(h:Ray.Ex3 (YA H))(h':Ray.Ex3 (YA H).op) :
  Ray.Ex (YA H) (fun a=>a≠0)∧Ray.Ex (YA H).op (fun a=>a.unop≠0) :=⟨Ray.PY _ (US H hg hs) h,Ray.W1 (Ray.PY _ (US H hg hs).op h')⟩
end
namespace Ray
section Crown
variable {S:Type} [SemigroupWithZero S]{R:Ray S}
def ZB (R:Ray S):Prop:=∃L:ℕ,∀(m:ℕ)(ρ:ℕ→ S),(∀i,1≤ i→ i≤ m→ R.N (ρ i)) → (∀i,1≤ i→ i < m→ Cd i (ρ i) (ρ (i+1))∧R.Jn i (ρ i) (ρ (i+1)))→ m≤ L
theorem W2 {a b:S}(ha:a≠0)(h:Cdm R a b)(h1:¬LD a b):R.N a:=by
 by_contra hn;obtain⟨e,_,h2,h3⟩:=h;have h4:e*a=e:=R.mul_id hn (by rw[h2];exact ha)
 exact h1 ⟨b,by rw[←h2,h4,h3]⟩
theorem W3 {a b:S}(ha:a≠0)(h:Dmn R a b)(h1:¬RD a b):R.N a:=by
 by_contra hn;obtain⟨e,_,h2,h3⟩:=h;have h4:a*e=e:=R.id_mul hn (by rw[h2];exact ha)
 exact h1 ⟨b,by rw[←h2,h4,h3]⟩
def U1 (R:Ray S)(i:ℕ)(a b:S):Prop :=a≠0∧(Odd i→ Cdm R a b∧¬LD a b∧¬LD b a)∧(Even i→ Dmn R a b∧¬RD a b∧¬RD b a)
theorem TC (hz:ZB R)(q:ℕ)(u:ℕ→ S)
  (h:∀j < 2*(q+1),U1 R j (u j) (u ((j+1) % (2*(q+1))))):False:=by
 obtain⟨L,hL⟩:=hz;have h':∀i,U1 R i (u (i % (2*(q+1)))) (u ((i+1) % (2*(q+1)))):=by
  intro i;obtain⟨h0,h1,h2⟩:=h (i % (2*(q+1))) (Nat.mod_lt _ (by omega))
  rw[Nat.mod_add_mod]at h1 h2;have h3:i % (2*(q+1)) % 2=i % 2:=Nat.mod_mul_right_mod _ _ _;exact⟨h0,fun h=>h1 (Nat.odd_iff.2 (h3.trans (Nat.odd_iff.1 h))),fun h=>h2 (Nat.even_iff.2 (h3.trans (Nat.even_iff.1 h)))⟩
 have:=hL (L+1) (fun i=>u (i % (2*(q+1)))) (fun i _ _=>?_) fun i _ _=>?_
 ·omega
 ·obtain⟨h0,h1,h2⟩:=h' i;rcases Nat.even_or_odd i with h|h
  ·exact W3 h0 (h2 h).1 (h2 h).2.1
  ·exact W2 h0 (h1 h).1 (h1 h).2.1
 ·obtain⟨-,h1,h2⟩:=h' i;exact⟨⟨fun h g=>⟨fun e=>(h1 h).2.2 ⟨g,e⟩,fun e=>(h1 h).2.1 ⟨g,e⟩⟩,fun h g=>⟨fun e=>(h2 h).2.2 ⟨g,e⟩,fun e=>(h2 h).2.1 ⟨g,e⟩⟩⟩,fun h=>(h1 h).1,fun h=>(h2 h).1⟩
theorem ZB.op (hz:ZB R):ZB R.op:=by
 obtain⟨L,hL⟩:=hz;refine⟨L+1,fun m ρ hN hC=>?_⟩
 have:=hL (m - 1) (fun i=>(ρ (i+1)).unop) (fun i h1 h2=>hN _ (by omega) (by omega))
  fun i h1 h2=>?_
 ·omega
 ·obtain⟨⟨h3,h4⟩,h5,h6⟩:=hC (i+1) (by omega) (by omega)
  have t:=fun {x y z:Sᵐᵒᵖ} (h:x=y*z)=>congrArg QY h;refine⟨⟨fun h g=>?_,fun h g=>?_⟩,fun h=>?_,fun h=>?_⟩
  ·obtain⟨h7,h8⟩:=h4 h.add_one (.op g);exact⟨fun e=>h7 (QE e),fun e=>h8 (QE e)⟩
  ·obtain⟨h7,h8⟩:=h3 h.add_one (.op g);exact⟨fun e=>h7 (QE e),fun e=>h8 (QE e)⟩
  ·obtain⟨e,he,h7,h8⟩:=h6 h.add_one;exact⟨e.unop,he,t h7.symm |>.symm,t h8.symm |>.symm⟩
  ·obtain⟨e,he,h7,h8⟩:=h5 h.add_one;exact⟨e.unop,he,t h7.symm |>.symm,t h8.symm |>.symm⟩
theorem T9 (hz:ZB R)
  (h:∀f g h k m₁ m₂ n₁ n₂,R.N m₂→ R.N n₂→ h*f=k*g→ h*f≠0→ m₂*m₁*f≠0 → k*n₁*n₂≠0→ ¬RD f g→ ¬RD g (m₂*m₁*f)→ ¬RD h (m₂*m₁)→ ¬RD m₁ h → ¬LD h (k*n₁*n₂)→ ¬LD k h→ ¬LD g (n₁*n₂)→ ¬LD n₁ g→ False):Ex3 R where
 Sq:=h
 C4 a b c d ha hb hc hd h1 h2 h3 h4 n1 n2 n3 n4 n5 n6 n7 n8:=by
  refine TC hz 1 (fun | 0=>d | 1=>a | 2=>b | _=>c) fun j hj=>?_;have o:∀{i:ℕ},i % 2=0→ ¬Odd i:=fun h h'=>by have:=Nat.odd_iff.1 h';omega
  have o':∀{i:ℕ},i % 2=1→ ¬Even i:=fun h h'=>by have:=Nat.even_iff.1 h';omega
  obtain rfl|rfl|rfl|rfl:j=0∨j=1∨j=2∨j=3:=by omega
  ·exact⟨hd,fun h=>(o rfl h).elim,fun _=>⟨h4,n7,n8⟩⟩
  ·exact⟨ha,fun _=>⟨h1,n1,n2⟩,fun h=>(o' rfl h).elim⟩
  ·exact⟨hb,fun h=>(o rfl h).elim,fun _=>⟨h2,n3,n4⟩⟩
  ·exact⟨hc,fun _=>⟨h3,n5,n6⟩,fun h=>(o' rfl h).elim⟩
 C6 a b c d e f ha hb hc hd he hf h1 h2 h3 h4 h5 h6 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12:=by
  refine TC hz 2 (fun | 0=>f | 1=>a | 2=>b | 3=>c | 4=>d | _=>e) fun j hj=>?_;have o:∀{i:ℕ},i % 2=0→ ¬Odd i:=fun h h'=>by have:=Nat.odd_iff.1 h';omega
  have o':∀{i:ℕ},i % 2=1→ ¬Even i:=fun h h'=>by have:=Nat.even_iff.1 h';omega
  obtain rfl|rfl|rfl|rfl|rfl|rfl :
   j=0∨j=1∨j=2∨j=3∨j=4∨j=5:=by omega
  ·exact⟨hf,fun h=>(o rfl h).elim,fun _=>⟨h6,n11,n12⟩⟩
  ·exact⟨ha,fun _=>⟨h1,n1,n2⟩,fun h=>(o' rfl h).elim⟩
  ·exact⟨hb,fun h=>(o rfl h).elim,fun _=>⟨h2,n3,n4⟩⟩
  ·exact⟨hc,fun _=>⟨h3,n5,n6⟩,fun h=>(o' rfl h).elim⟩
  ·exact⟨hd,fun h=>(o rfl h).elim,fun _=>⟨h4,n7,n8⟩⟩
  ·exact⟨he,fun _=>⟨h5,n9,n10⟩,fun h=>(o' rfl h).elim⟩
end Crown
end Ray
section Square
variable {K A:Type} [Field K][Ring A][Algebra K A]
theorem X6 {P I Ar:Type} [SemigroupWithZero P]{b:P→ A}(hb:KD K b)
  (p:I→ I→ P)(src tgt:Ar→ I)(σ:Ar→ P)
  (c1:∀e u,p (tgt e) u≠0→ p (src e) u=p (tgt e) u*σ e∧p (src e) u≠0)
  (c2:∀e u,p (tgt e) u=0→ p (src e) u≠0→ ∀t,p (src e) u≠t*σ e)
  (d1:∀e u,p u (src e)≠0→ p u (tgt e)=σ e*p u (src e)∧p u (tgt e)≠0)
  (d2:∀e u,p u (src e)=0→ p u (tgt e)≠0→ ∀t,p u (tgt e)≠σ e*t)
  (u0:I)(hid:p u0 u0*p u0 u0=p u0 u0)(h0:p u0 u0≠0) :
  ∃π:I→ I→ A →ₗ[K] K,(∀e u a,π (src e) u (a*b (σ e))=π (tgt e) u a) ∧(∀e u a,π u (tgt e) (b (σ e)*a)=π u (src e) a) ∧(∀u w,π u w≠0→ p u w≠0)∧π u0 u0 1≠0:=by
 classical
 let B:=Module.Basis.mk hb.li hb.sp;have hB:∀s,B s=b s:=fun s=>Module.Basis.mk_apply hb.li hb.sp s;obtain⟨κ,hκ⟩:∃κ:P→ A →ₗ[K] K,∀s t,κ s (b t)=if s=t∧s≠0 then 1 else 0:=by
  refine⟨fun s=>if h:s≠0 then B.coord ⟨s,h⟩ else 0,fun s t=>?_⟩
  by_cases hs:s≠0
  ·by_cases h2:t=0
   ·subst h2;rw[hb.zero,map_zero,if_neg (fun h=>h.2 h.1)]
   ·change (if h:s≠0 then B.coord ⟨s,h⟩ else 0) (b t)=_
    rw[dif_pos hs,←hB ⟨t,h2⟩,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply];simp only[Subtype.mk.injEq,hs,ne_eq,not_false_eq_true,and_true,eq_comm]
  ·simp[hs]
 refine⟨fun u w=>κ (p u w),fun e u a=>?_,fun e u a=>?_,fun u w h h1=>?_,?_⟩
 ·refine congrFun (congrArg DFunLike.coe (B.ext (f₁:=κ (p (src e) u) ∘ₗ Q7 K
   (b (σ e))) (f₂:=κ (p (tgt e) u)) fun t=>?_)) a
  rw[QN,LinearMap.mulRight_apply,hB,hb.mul,hκ,hκ];refine if_congr ⟨fun h=>?_,fun h=>?_⟩ rfl rfl
  ·by_cases h2:p (tgt e) u=0
   ·exact absurd h.1 (c2 e u h2 h.2 _)
   ·have h3:=(c1 e u h2).1;exact⟨hb.cr (σ e) _ _ (h3.symm.trans h.1) (by rw[←h3];exact h.2),h2⟩
  ·have h3:=c1 e u h.2;exact⟨by rw[h3.1,h.1],h3.2⟩
 ·refine congrFun (congrArg DFunLike.coe (B.ext (f₁:=κ (p u (tgt e)) ∘ₗ Q6 K
   (b (σ e))) (f₂:=κ (p u (src e))) fun t=>?_)) a
  rw[QN,LinearMap.mulLeft_apply,hB,hb.mul,hκ,hκ];refine if_congr ⟨fun h=>?_,fun h=>?_⟩ rfl rfl
  ·by_cases h2:p u (src e)=0
   ·exact absurd h.1 (d2 e u h2 h.2 _)
   ·have h3:=(d1 e u h2).1;exact⟨hb.cl (σ e) _ _ (h3.symm.trans h.1) (by rw[←h3];exact h.2),h2⟩
  ·have h3:=d1 e u h.2;exact⟨by rw[h3.1,h.1],h3.2⟩
 ·refine h (B.ext fun t=>?_);rw[hB,hκ,h1];simp
 ·have h3:κ (p u0 u0) ∘ₗ Q6 K (b (p u0 u0))=κ (p u0 u0):=by
   refine B.ext fun t=>?_;rw[QN,LinearMap.mulLeft_apply,hB,hb.mul,hκ,hκ];refine if_congr ⟨fun h=>⟨?_,h0⟩,fun h=>⟨?_,h0⟩⟩ rfl rfl
   ·exact hb.cl (p u0 u0) _ _ (hid.trans h.1) (by rw[hid];exact h0)
   ·rw[←h.1,hid]
  have h4:=congrFun (congrArg DFunLike.coe h3) 1;rw[QN,LinearMap.mulLeft_apply,mul_one,hκ,if_pos ⟨rfl,h0⟩]at h4;rw[←h4];exact one_ne_zero
def sqs:Fin 8→ Fin 8:=![0,0,1,2,1,4,6,7]
def sqt:Fin 8→ Fin 8:=![1,2,3,3,4,5,2,6]
def sqv:Fin 16→ Fin 8:=![0,0,1,1,1,2,2,2,3,3,4,4,5,6,6,7]
def Y0 (j k:Fin 16):ℕ:=if (j.1,k.1)∈([(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(0,3),(1,4),(0,5),(1,6),(0,9),(1,8),(1,9),(0,10),(1,11),(1,12),(2,8),(3,9),(4,8),(4,9),(3,10),(4,11),(4,12),(5,9),(6,8),(6,9),(7,8),(11,12),(13,6),(14,7),(13,8),(13,9),(14,8),(15,14),(15,7),(15,8)]:List (ℕ × ℕ)) then 1 else 0
def Y1 (j k:Fin 16):ℕ:=if (j.1,k.1)∈([(7,9),(14,9),(15,9)]:List (ℕ × ℕ)) then 1 else 0
def sqP (u w:Fin 8):Bool:=decide ((u.1,w.1)∈([(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(0,1),(0,2),(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(4,5),(6,2),(6,3),(7,6),(7,2),(7,3)]:List (ℕ × ℕ)))
theorem UA (l:K)(p:Fin 16→ Prop) [DecidablePred p](j j':Fin 16)
  (h0:∑ k,(if p k then Y0 j k*Y0 k j' else 0)=Y0 j j')
  (h1:∑ k,(if p k then Y0 j k*Y1 k j'+Y1 j k*Y0 k j' else 0)=Y1 j j')
  (h2:∑ k,(if p k then Y1 j k*Y1 k j' else 0)=0) :
  ∑ k,(if p k then ((Y0 j k:K)+l*Y1 j k)*((Y0 k j':K)+l*Y1 k j') else 0) =
   (Y0 j j':K)+l*Y1 j j':=by
 have e0:=congrArg (Nat.cast (R:=K)) h0;have e1:=congrArg (Nat.cast (R:=K)) h1;have e2:=congrArg (Nat.cast (R:=K)) h2;rw[Nat.cast_sum]at e0 e1 e2;have h:∀k,(if p k then ((Y0 j k:K)+l*Y1 j k)*((Y0 k j':K)+l*Y1 k j')
   else 0)=((if p k then Y0 j k*Y0 k j' else 0:ℕ):K) +
    l*((if p k then Y0 j k*Y1 k j'+Y1 j k*Y0 k j' else 0:ℕ):K) +
    l*l*((if p k then Y1 j k*Y1 k j' else 0:ℕ):K):=by
  intro k
  split_ifs <;> push_cast <;> ring
 rw[QT rfl fun k _=>h k,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,e0,e1,e2,Nat.cast_zero,mul_zero,add_zero]
set_option maxRecDepth 100000 in
theorem QAC:∀e j j',sqv j=sqs e→ sqP (sqt e) (sqv j')=true → ∑ k,(if sqv k=sqt e then Y0 j k*Y0 k j' else 0)=Y0 j j' ∧∑ k,(if sqv k=sqt e then Y0 j k*Y1 k j'+Y1 j k*Y0 k j' else 0)=Y1 j j' ∧∑ k,(if sqv k=sqt e then Y1 j k*Y1 k j' else 0)=0:=by decide +kernel
set_option maxRecDepth 100000 in
theorem QAD:∀e j j',sqv j'=sqt e→ sqP (sqv j) (sqs e)=true → ∑ k,(if sqv k=sqs e then Y0 j k*Y0 k j' else 0)=Y0 j j' ∧∑ k,(if sqv k=sqs e then Y0 j k*Y1 k j'+Y1 j k*Y0 k j' else 0)=Y1 j j' ∧∑ k,(if sqv k=sqs e then Y1 j k*Y1 k j' else 0)=0:=by decide +kernel
theorem V2 [Infinite K][FiniteDimensional K A](hrep:RepFinite A)(s:Fin 8→ A)
  (π:Fin 8→ Fin 8→ A →ₗ[K] K)
  (hR:∀e k a,π (sqs e) k (a*s e)=π (sqt e) k a)
  (hL:∀e k a,π k (sqt e) (s e*a)=π k (sqs e) a)
  (hP:∀u w,π u w≠0→ sqP u w=true)(h1:π 1 1 1≠0):False:=by
 refine PU hrep sqv sqs sqt s (fun l j k=>(Y0 j k:K)+l*Y1 j k) π 2 Set.univ
  Set.infinite_univ hR hL h1 (fun l _=>?_) (fun l _ e j j' h h'=>?_)
  (fun l _ e j j' h h'=>?_) ?_
 ·simp[Y0,Y1]
 ·obtain⟨a0,a1,a2⟩:=QAC e j j' h (hP _ _ h');exact UA l _ j j' a0 a1 a2
 ·obtain⟨a0,a1,a2⟩:=QAD e j j' h (hP _ _ h');exact UA l _ j j' a0 a1 a2
 intro l _ m _ hlm F hF;have q0:=hF 4 2 10 rfl rfl;have q1:=hF 4 2 11 rfl rfl;have q2:=hF 4 3 11 rfl rfl;have q3:=hF 5 10 12 rfl rfl;have q4:=hF 0 0 3 rfl rfl;have q5:=hF 0 0 4 rfl rfl;have q6:=hF 0 0 2 rfl rfl;have q7:=hF 0 1 2 rfl rfl;have q8:=hF 0 1 3 rfl rfl;have q9:=hF 1 1 5 rfl rfl;have q10:=hF 6 13 5 rfl rfl;have q11:=hF 6 14 5 rfl rfl;have q12:=hF 6 14 6 rfl rfl;have q13:=hF 7 15 13 rfl rfl;have q14:=hF 2 2 8 rfl rfl;have q15:=hF 2 2 9 rfl rfl;have q16:=hF 2 3 8 rfl rfl;have q17:=hF 2 3 9 rfl rfl;have q18:=hF 2 4 8 rfl rfl;have q19:=hF 2 4 9 rfl rfl;have q20:=hF 3 7 8 rfl rfl;have q21:=hF 3 7 9 rfl rfl;simp[sqv,sqs,sqt,Y0,Y1,Fin.sum_univ_succ]at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21
 have:(l - m)*F 2 2=0:=by
  grind
 exact(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hlm)
end Square
namespace Ray
section SquareRay
variable {K A P:Type} [Field K][Ring A][Algebra K A][Infinite K][FiniteDimensional K A]
 [SemigroupWithZero P]{b:P→ A}
set_option maxHeartbeats 1600000 in
theorem square (R:Ray P)(hrep:RepFinite A)(hb:KD K b) :
  ∀f g h k m₁ m₂ n₁ n₂,R.N m₂→ R.N n₂→ h*f=k*g→ h*f≠0→ m₂*m₁*f≠0 → k*n₁*n₂≠0 → ¬RD f g→ ¬RD g (m₂*m₁*f)→ ¬RD h (m₂*m₁)→ ¬RD m₁ h → ¬LD h (k*n₁*n₂)→ ¬LD k h→ ¬LD g (n₁*n₂)→ ¬LD n₁ g→ False:=by
 intro f g h k m₁ m₂ n₁ n₂ Nm₂ Nn₂ sq z03 z05 z73 a1 a2 a3 a4 a5 a6 a7 a8;have mid:∀x y:P,x*y≠0→ ∃e,¬R.N e∧x*e=x∧e*y=y:=by
  intro x y hxy;obtain⟨e,he,h1⟩:=R.Y3 (QB hxy);exact⟨e,he,h1,R.id_mul he fun h0=>hxy (by rw[←h1,QA,h0,mul_zero])⟩
 have nl:∀{x s:P},¬R.N x→ R.N s→ x≠0→ ∀t,x≠t*s:=by
  intro x s hx hs h0 t ht;by_cases h3:R.N t
  ·exact hx (ht▸R.N_mul h3 hs (ht▸h0))
  ·exact hx (by rw[ht,R.id_mul h3 (ht▸h0)];exact hs)
 have nr:∀{x s:P},¬R.N x→ R.N s→ x≠0→ ∀t,x≠s*t:=by
  intro x s hx hs h0 t ht;by_cases h3:R.N t
  ·exact hx (ht▸R.N_mul hs h3 (ht▸h0))
  ·exact hx (by rw[ht,R.mul_id h3 (ht▸h0)];exact hs)
 have z23':k*g≠0:=sq▸z03;have z15:=QB z05;have z04:m₁*f≠0:=QC (a:=m₂) (by rwa [←QA])
 have z63:=QB z73;have z72:n₁*n₂≠0:=QC (a:=k) (by rwa [←QA])
 have z01:=QC z03;have z02:=QC z23';have z13:=QB z03;have z23:=QB z23';have z14:=QC z15;have z45:=QB z15;have z62:=QB z72;have z76:=QC z72;obtain⟨ε0,ne0,i0f⟩:=R.Y3 z01;obtain⟨ε1,ne1,i1h,i1f⟩:=mid _ _ z03;obtain⟨ε2,ne2,i2k,i2g⟩:=mid _ _ z23';obtain⟨ε3,ne3,i3h⟩:=R.Y9 z13;obtain⟨ε4,ne4,i4m',i4m⟩:=mid _ _ z15;obtain⟨ε5,ne5,i5m⟩:=R.Y9 z45;obtain⟨ε6,ne6,i6n,i6n'⟩:=mid _ _ z72;obtain⟨ε7,ne7,i7n⟩:=R.Y3 z76;have i0g:g*ε0=g:=R.mul_id ne0 fun h0=>z03 (by rw[←i0f,←QA,sq,QA,h0,mul_zero])
 have i1m:m₁*ε1=m₁:=R.mul_id ne1 fun h0=>z04 (by rw[←i1f,←QA,h0,zero_mul])
 have i2n:ε2*n₁=n₁:=R.id_mul ne2 fun h0=>z63 (by rw[←i2k,QA,h0,mul_zero])
 have i3k:ε3*k=k:=R.id_mul ne3 fun h0=>z03 (by rw[←i3h,QA,sq,←QA,h0,zero_mul])
 have z00:ε0≠0:=fun h0=>z01 (by rw[←i0f,h0,mul_zero])
 have z11:ε1≠0:=fun h0=>z01 (by rw[←i1f,h0,zero_mul])
 have z22:ε2≠0:=fun h0=>z02 (by rw[←i2g,h0,zero_mul])
 have z33:ε3≠0:=fun h0=>z13 (by rw[←i3h,h0,zero_mul])
 have z44:ε4≠0:=fun h0=>z14 (by rw[←i4m,h0,zero_mul])
 have z55:ε5≠0:=fun h0=>z45 (by rw[←i5m,h0,zero_mul])
 have z66:ε6≠0:=fun h0=>z76 (by rw[←i6n',h0,zero_mul])
 have z77:ε7≠0:=fun h0=>z76 (by rw[←i7n,h0,mul_zero])
 have cr:∀{x y e:P},¬R.N e→ x*e=x→ y*e=y→ x≠0→ ¬RD x y→ R.N x:=by
  intro x y e he h1 h2 h0 h3;by_contra hx;have h4:=R.id_mul hx (h1.symm▸h0);exact h3 ⟨y,by rw[←h1,h4,h2]⟩
 have cl:∀{x y e:P},¬R.N e→ e*x=x→ e*y=y→ x≠0→ ¬LD x y→ R.N x:=by
  intro x y e he h1 h2 h0 h3;by_contra hx;have h4:=R.mul_id hx (h1.symm▸h0);exact h3 ⟨y,by rw[←h1,h4,h2]⟩
 have Nf:R.N f:=cr ne0 i0f i0g z01 a1;have Ng:R.N g:=cr (y:=m₂*m₁*f) ne0 i0g (by rw[QA,i0f]) z02 a2
 have Nh:R.N h:=cr (y:=m₂*m₁) ne1 i1h (by rw[QA,i1m]) z13 a3
 have Nm₁:R.N m₁:=cr ne1 i1m i1h z14 a4;have Nk:R.N k:=cl ne3 i3k i3h z23 a6;have Nn₁:R.N n₁:=cl ne2 i2n i2g z62 a8;let p:Fin 8→ Fin 8→ P:=![![ε0,f,g,h*f,m₁*f,m₂*m₁*f,0,0],![0,ε1,0,h,m₁,m₂*m₁,0,0],![0,0,ε2,k,0,0,0,0],![0,0,0,ε3,0,0,0,0],![0,0,0,0,ε4,m₂,0,0],![0,0,0,0,0,ε5,0,0],![0,0,n₁,k*n₁,0,0,ε6,0],![0,0,n₁*n₂,k*n₁*n₂,0,0,n₂,ε7]];let σ:Fin 8→ P:=![f,g,h,k,m₁,m₂,n₁,n₂];have i11:ε1*ε1=ε1:=R.id_mul ne1 fun h0=>z01 (by rw[←i1f,←i1f,←QA,h0,zero_mul])
 have b1:¬RD g f:=fun⟨t,ht⟩=>a2 ⟨m₂*m₁*t,by rw[QA (m₂*m₁) t g,←ht]⟩
 have b2:¬RD g (m₁*f):=fun⟨t,ht⟩=>a2 ⟨m₂*t,by rw[QA,QA,ht]⟩
 have b3:¬RD h m₁:=fun⟨t,ht⟩=>a3 ⟨m₂*t,by rw[QA,←ht]⟩
 have b4:¬LD g n₁:=fun⟨t,ht⟩=>a7 ⟨t*n₂,by rw[←QA,←ht]⟩
 have b5:¬LD h (k*n₁):=fun⟨t,ht⟩=>a5 ⟨t*n₂,by rw[←QA,←ht]⟩
 have b6:¬LD h k:=fun⟨t,ht⟩=>a5 ⟨t*(n₁*n₂),by rw[←QA,←ht,QA]⟩
 obtain⟨π,h1,h2,h3,h4⟩:=X6 hb p sqs sqt σ
  (by
   intro e u
   fin_cases e <;> fin_cases u <;> first
    | exact fun h=>absurd rfl h
    | exact fun _=>⟨rfl,by assumption⟩
    | exact fun _=>⟨sq,by assumption⟩
    | exact fun _=>⟨QA _ _ _,by assumption⟩
    | exact fun _=>⟨i1f.symm,by assumption⟩
    | exact fun _=>⟨i2g.symm,by assumption⟩
    | exact fun _=>⟨i3h.symm,by assumption⟩
    | exact fun _=>⟨i3k.symm,by assumption⟩
    | exact fun _=>⟨i4m.symm,by assumption⟩
    | exact fun _=>⟨i5m.symm,by assumption⟩
    | exact fun _=>⟨i2n.symm,by assumption⟩
    | exact fun _=>⟨i6n'.symm,by assumption⟩)
  (by
   intro e u
   fin_cases e <;> fin_cases u <;> first
    | exact fun _ h=>absurd rfl h
    | exact fun h=>absurd h (by assumption)
    | exact fun _ _=>nl (by assumption) (by assumption) (by assumption)
    | exact fun _ _ t ht=>a1 ⟨t,ht⟩
    | exact fun _ _ t ht=>a2 ⟨t,ht⟩
    | exact fun _ _ t ht=>a3 ⟨t,ht⟩
    | exact fun _ _ t ht=>a4 ⟨t,ht⟩
    | exact fun _ _ t ht=>b1 ⟨t,ht⟩
    | exact fun _ _ t ht=>b2 ⟨t,ht⟩
    | exact fun _ _ t ht=>b3 ⟨t,ht⟩)
  (by
   intro e u
   fin_cases e <;> fin_cases u <;> first
    | exact fun h=>absurd rfl h
    | exact fun _=>⟨rfl,by assumption⟩
    | exact fun _=>⟨sq,by assumption⟩
    | exact fun _=>⟨QA _ _ _,by assumption⟩
    | exact fun _=>⟨i0f.symm,by assumption⟩
    | exact fun _=>⟨i0g.symm,by assumption⟩
    | exact fun _=>⟨i1h.symm,by assumption⟩
    | exact fun _=>⟨i2k.symm,by assumption⟩
    | exact fun _=>⟨i1m.symm,by assumption⟩
    | exact fun _=>⟨i4m'.symm,by assumption⟩
    | exact fun _=>⟨i6n.symm,by assumption⟩
    | exact fun _=>⟨i7n.symm,by assumption⟩)
  (by
   intro e u
   fin_cases e <;> fin_cases u <;> first
    | exact fun _ h=>absurd rfl h
    | exact fun h=>absurd h (by assumption)
    | exact fun _ _=>nr (by assumption) (by assumption) (by assumption)
    | exact fun _ _ t ht=>a5 ⟨t,ht⟩
    | exact fun _ _ t ht=>a6 ⟨t,ht⟩
    | exact fun _ _ t ht=>a7 ⟨t,ht⟩
    | exact fun _ _ t ht=>a8 ⟨t,ht⟩
    | exact fun _ _ t ht=>b4 ⟨t,ht⟩
    | exact fun _ _ t ht=>b5 ⟨t,ht⟩
    | exact fun _ _ t ht=>b6 ⟨t,ht⟩) 1 i11 z11
 refine V2 hrep (fun e=>b (σ e)) π h1 h2 (fun u w h=>?_) h4;have h5:=h3 u w h
 revert h5
 fin_cases u <;> fin_cases w <;> first|exact fun _=>rfl|exact fun h=>absurd rfl h
theorem V3 (R:Ray P)(hrep:RepFinite A)(hb:KD K b) :
  ∀f g h k m₁ m₂ n₁ n₂,R.op.N m₂→ R.op.N n₂→ h*f=k*g→ (h*f).unop≠0 → (m₂*m₁*f).unop≠0→ (k*n₁*n₂).unop≠0 → ¬RD f g→ ¬RD g (m₂*m₁*f)→ ¬RD h (m₂*m₁)→ ¬RD m₁ h → ¬LD h (k*n₁*n₂)→ ¬LD k h→ ¬LD g (n₁*n₂)→ ¬LD n₁ g→ False:=by
 intro f g h k m₁ m₂ n₁ n₂ q2 q3 sq z1 z2 z3 a1 a2 a3 a4 a5 a6 a7 a8;rw[YS]at a5 a6 a7 a8;rw[JC]at a1 a2 a3 a4;have sq':g.unop*k.unop=f.unop*h.unop:=(congrArg QY sq).symm;simp only[QO,←QA]at z1 z2 z3 a2 a3 a5 a7;exact square R hrep hb k.unop h.unop g.unop f.unop n₁.unop n₂.unop m₁.unop m₂.unop q3 q2 sq'
  (sq'▸z1) z3 z2 a6 a5 a7 a8 a2 a1 a3 a4
end SquareRay
end Ray
section
variable {K A:Type} [Field K][Ring A][Algebra K A]{n:ℕ}{e:Fin n→ A}
theorem UT [Infinite K][FiniteDimensional K A](H:RH K e){g:Submodule K A→ A}
  (hg:Gen e g)(hs:JR H g):Ray.Ex3 (YA H)∧Ray.Ex3 (YA H).op:=by
 obtain⟨b,hb⟩:=PN H hg hs;have hz:Ray.ZB (YA H):=PD H hg hs;exact⟨Ray.T9 hz (Ray.square _ H.rep hb),Ray.T9 hz.op fun f g h k m₁ m₂ n₁ n₂ q1 q2 q3 a b c =>
  Ray.V3 _ H.rep hb f g h k m₁ m₂ n₁ n₂ q1 q2 q3
   (fun h=>a (QE h)) (fun h=>b (QE h))
   fun h=>c (QE h)⟩
end
namespace Ray
def Uni {S:Type} [SemigroupWithZero S](R:Ray S)(V:S→ Prop):Prop:=∀z μ a c b d,z≠0→ ¬V z → V μ→ R.Cdm z μ→ R.Dmn z μ→ R.N a→ R.N b→ R.N c→ R.N d→ a*c=μ→ b*d=μ→ ¬R.YD (a,c) (b,d) → ∀ν,V ν→ R.N ν→ R.Cdm z ν→ R.Dmn z ν→ ν=μ
noncomputable def shf {S:Type} [SemigroupWithZero S](T:S→ Prop)(θ ρ:S):S :=open Classical in if h:ρ≠0∧∃s,Sh T θ ρ s then h.2.choose else 0
theorem JQ {S:Type} [SemigroupWithZero S]{T:S→ Prop}{θ ρ:S}(h:shf T θ ρ≠0) :
  ρ≠0∧Sh T θ ρ (shf T θ ρ):=by
 unfold shf at h ⊢
 split_ifs at h ⊢ with h1
 ·exact⟨h1.1,h1.2.choose_spec⟩
 ·exact absurd rfl h
section ShfL
variable {S:Type} [SemigroupWithZero S](R:Ray S)
theorem N_l {a b:S}(h:R.N b)(h0:a*b≠0):R.N (a*b):=by
 by_cases ha:R.N a
 ·exact R.N_mul ha h h0
 ·rw[R.id_mul ha h0];exact h
theorem N_r {a b:S}(h:R.N a)(h0:a*b≠0):R.N (a*b):=by
 by_cases hb:R.N b
 ·exact R.N_mul h hb h0
 ·rw[R.mul_id hb h0];exact h
variable {R}{z:S}{T:S→ Prop}{θ ρ₀ σ₀:S}
theorem KV:shf T θ 0=0:=by unfold shf;simp
theorem YW.K1 (h:YW R z T θ ρ₀ σ₀){ρ s:S}(h1:ρ≠0)(h2:Sh T θ ρ s):shf T θ ρ=s:=by
 have h3:ρ≠0∧∃s,Sh T θ ρ s:=⟨h1,s,h2⟩;have h4:shf T θ ρ=h3.2.choose:=by unfold shf;exact dif_pos h3
 rw[h4];exact h.uniq ρ _ _ h1 h3.2.choose_spec h2
theorem YW.N1 (h:YW R z T θ ρ₀ σ₀){ρ s:S}(h1:ρ≠0)(h2:Sh T θ ρ s):R.N ρ:=by
 obtain⟨-,u,a,v,ha,rfl,-⟩:=h2;exact R.N_r (R.N_l (h.arr a ha).1 (QB h1)) h1
theorem YW.N2 (h:YW R z T θ ρ₀ σ₀){ρ s:S}(h2:Sh T θ ρ s):R.N s∧¬R.Q9 s:=by
 obtain⟨h0,u,a,v,ha,-,rfl⟩:=h2;have e1:u*θ*a*v=(u*θ)*(a*v):=by simp only[QA]
 rw[e1]at h0 ⊢;have h3:=R.N_l h.nθ (QB h0);have h4:=R.N_r (h.arr a ha).1 (QC h0);exact⟨R.N_mul h3 h4 h0,fun h5=>h5.2 _ _ h3 h4 rfl⟩
theorem YW.l0 {ρ σ:S}(h1:∀t,Sh T θ ρ t→ t*σ=0):shf T θ ρ*σ=0:=by
 by_cases h2:shf T θ ρ=0
 ·rw[h2,zero_mul]
 ·exact h1 _ (JQ h2).2
theorem YW.r0 {ρ σ:S}(h1:∀t,Sh T θ σ t→ ρ*t=0):ρ*shf T θ σ=0:=by
 by_cases h2:shf T θ σ=0
 ·rw[h2,mul_zero]
 ·exact h1 _ (JQ h2).2
theorem YW.m1 (h:YW R z T θ ρ₀ σ₀)(h0:ρ₀*σ₀≠0) :
  shf T θ (ρ₀*σ₀)=z∧shf T θ ρ₀*σ₀=0∧ρ₀*shf T θ σ₀=0:=by
 rcases h.main with⟨-,h1,h2,h3⟩|⟨h1,-⟩
 ·exact⟨h.K1 h0 h1,YW.l0 h2,YW.r0 h3⟩
 ·exact absurd h1 h0
theorem YW.m0 (h:YW R z T θ ρ₀ σ₀)(h0:ρ₀*σ₀=0)(h3:ρ₀≠0)(h4:σ₀≠0) :
  (shf T θ ρ₀*σ₀=z∧ρ₀*shf T θ σ₀=0)∨(shf T θ ρ₀*σ₀=0∧ρ₀*shf T θ σ₀=z):=by
 rcases h.main with⟨h1,-⟩|⟨-,⟨⟨t,h1,h2⟩,h5⟩|⟨⟨t,h1,h2⟩,h5⟩⟩
 ·exact absurd h0 h1
 ·right;rw[h.K1 h4 h1];exact⟨YW.l0 h5,h2⟩
 ·left;rw[h.K1 h3 h1];exact⟨h2,YW.r0 h5⟩
theorem YW.tt (h:YW R z T θ ρ₀ σ₀){ρ σ:S}(h3:ρ≠0)(h4:σ≠0) :
  shf T θ ρ*shf T θ σ=0:=by
 by_cases h1:shf T θ ρ=0
 ·rw[h1,zero_mul]
 by_cases h2:shf T θ σ=0
 ·rw[h2,mul_zero]
 exact(h.once ρ σ _ _ h3 h4 (JQ h1).2 (JQ h2).2).2
theorem YW.cases (h:YW R z T θ ρ₀ σ₀){ρ σ:S}(h1:R.N ρ)(h2:R.N σ)(h3:ρ≠0)(h4:σ≠0) :
  (shf T θ (ρ*σ)=shf T θ ρ*σ∧ρ*shf T θ σ=0)∨(shf T θ (ρ*σ)=ρ*shf T θ σ∧shf T θ ρ*σ=0) ∨
  (ρ=ρ₀∧σ=σ₀):=by
 by_cases h0:ρ*σ=0
 ·rw[h0,KV];by_cases h5:shf T θ ρ*σ=0
  ·by_cases h6:ρ*shf T θ σ=0
   ·exact Or.inl ⟨h5.symm,h6⟩
   ·exact Or.inr (Or.inr (h.zr ρ σ _ h1 h2 h0 h3 h4 (JQ (QC h6)).2 h6))
  ·exact Or.inr (Or.inr (h.zl ρ σ _ h1 h2 h0 h3 h4 (JQ (QB h5)).2 h5))
 by_cases hs:shf T θ (ρ*σ)=0
 ·left;constructor
  ·by_contra h5;rw[hs]at h5;have h6:=(JQ (QB (Ne.symm h5))).2;obtain⟨-,u,a,v,ha,e1,e2⟩:=h6;refine h5 (hs.symm.trans (h.K1 h0 ⟨Ne.symm h5,u,a,v*σ,ha,?_,?_⟩))
   ·conv_lhs=>rw[e1]
    simp only[QA]
   ·conv_lhs=>rw[e2]
    simp only[QA]
  ·by_contra h5;have h6:=(JQ (QC h5)).2;obtain⟨-,u,a,v,ha,e1,e2⟩:=h6;refine h5 ((h.K1 h0 ⟨h5,ρ*u,a,v,ha,?_,?_⟩).symm.trans hs)
   ·conv_lhs=>rw[e1]
    simp only[QA]
   ·conv_lhs=>rw[e2]
    simp only[QA]
 ·rcases h.leib ρ σ _ h1 h2 h0 (JQ hs).2 with⟨t,h5,h6⟩|⟨t,h5,h6⟩|h5
  ·left;have h7:=h.K1 h3 h5;rw[h7];refine⟨h6.symm,YW.r0 fun t' ht'=>?_⟩;exact(h.once ρ σ t t' h3 h4 h5 ht').1.resolve_left (h6▸hs)
  ·right;left;have h7:=h.K1 h4 h5;rw[h7];refine⟨h6.symm,YW.l0 fun t' ht'=>?_⟩;exact(h.once ρ σ t' t h3 h4 ht' h5).1.resolve_right (h6▸hs)
  ·exact Or.inr (Or.inr h5)
end ShfL
end Ray
section Lift
open Ray
variable {K A:Type} [Field K][Ring A][Algebra K A]{n:ℕ}{e:Fin n→ A}
theorem TQ [FiniteDimensional K A](H:RH K e){U V:Q_S H}(h0:U*V≠0){u v:A}
  (hu:u∈U.1)(hu':u∉rd U.1)(hv:v∈V.1)(hv':v∉rd V.1) :
  u*v∈(U*V).1∧u*v∉rd (U*V).1:=by
 obtain⟨h1,h2⟩:=Y4 H h0;have h3:=(YF H).1 h0;rw[h2]at h3 ⊢;refine⟨QD hu hv,fun h=>h3 (nak ?_)⟩;obtain⟨j,l,hU⟩:=U.2;obtain⟨l',i,hV⟩:=V.2;obtain rfl:=JI H hU hV h3;have a:U.1*radK K A*V.1≤ rd (U.1*V.1) :=(hU.mul H hV).Y7 H (hU.J0 H hV _) h1.not_ge;have b1:rd U.1*V.1≤ rd (U.1*V.1):=by
  rw[rd,Submodule.sup_mul];exact sup_le (by rw[QA];exact le_sup_left) a
 have b2:U.1*rd V.1≤ rd (U.1*V.1):=by
  rw[rd,Submodule.mul_sup];refine sup_le (by rw[←QA];exact a) (by rw[←QA];exact le_sup_right)
 refine Submodule.mul_le.2 fun x hx y hy=>?_;obtain⟨c,hc⟩:=hU.J1 H hu hu' hx;obtain⟨c',hc'⟩:=hV.J1 H hv hv' hy;have e1:x*y=(x - c•u)*y+c•(u*(y - c'•v))+(c*c')•(u*v):=by simp only[sub_mul,mul_sub,smul_sub,QG,QF,smul_smul];abel
 rw[e1];exact add_mem (add_mem (b1 (QD hc hy))
  (QJ _ _ (b2 (QD hu hc')))) (QJ _ _ h)
theorem PZ [FiniteDimensional K A](H:RH K e){j i:Fin n}{W:Submodule K A}(h:Q8 e j i W)
  {g:A}(hg:g∈W)(hg':g∉rd W):W≤ Cor K e j j*Q4 K {g}*Cor K e i i:=by
 by_contra hn;have h1:Q8 e j i (Cor K e j j*Q4 K {g}*Cor K e i i) :=(Q8.cor H j j).J0 H (Q8.cor H i i) _;refine hg' (h.Y7 H h1 hn ?_);have h2:e j*g*e i∈Cor K e j j*Q4 K {g}*Cor K e i i:=by
  refine QD (QD ?_ (QL _)) ?_
  ·exact by change e _*e _*e _=e _;rw[H.id,H.id]
  ·exact by change e _*e _*e _=e _;rw[H.id,H.id]
 rwa [h.1 g hg]at h2
structure Lft [FiniteDimensional K A](H:RH K e)(ζ:Q_S H)(z:A)(G:Q_S H→ A):Prop where
 G0:G 0=0
 Gz:G ζ=z
 mem:∀ρ,ρ≠0→ G ρ∈ρ.1∧G ρ∉rd ρ.1
 idm:∀ρ i,ρ.1=Cor K e i i→ G ρ=e i
 mul:∀ρ σ,∃ε:K,G ρ*G σ=G (ρ*σ)+ε•z
theorem U2 [FiniteDimensional K A](H:RH K e){G:Q_S H→ A}(G0:G 0=0)
  (mem:∀ρ,ρ≠0→ G ρ∈ρ.1∧G ρ∉rd ρ.1)(idm:∀ρ i,ρ.1=Cor K e i i→ G ρ=e i)
  {ρ:Q_S H}(hρ:¬(YA H).N ρ)(σ:Q_S H):G ρ*G σ=G (ρ*σ):=by
 have hρ':¬∀i,ρ.1≠Cor K e i i:=hρ;push Not at hρ';obtain⟨k,hk⟩:=hρ';by_cases hσ:σ=0
 ·rw[hσ,mul_zero,G0,mul_zero]
 obtain⟨j,i,hR⟩:=σ.2;rw[idm ρ k hk];have hR':Q8 e k k ρ.1:=hk▸Q8.cor H k k;by_cases hkj:k=j
 ·subst hkj;have h1:ρ*σ=σ:=Subtype.ext (by rw[KH,hk];exact KS H hR ((YF H).1 hσ))
  rw[h1,hR.lu H (mem σ hσ).1]
 ·have h1:ρ*σ=0:=by
   by_contra h;have h2:=Y4 H h;exact hkj (JI H hR' hR (h2.2▸(YF H).1 h))
  rw[h1,G0,←hR.lu H (mem σ hσ).1,←QA,H.orth _ _ hkj,zero_mul]
theorem U3 [FiniteDimensional K A](H:RH K e){G:Q_S H→ A}(G0:G 0=0)
  (mem:∀ρ,ρ≠0→ G ρ∈ρ.1∧G ρ∉rd ρ.1)(idm:∀ρ i,ρ.1=Cor K e i i→ G ρ=e i)
  {ρ:Q_S H}(hρ:¬(YA H).N ρ)(σ:Q_S H):G σ*G ρ=G (σ*ρ):=by
 have hρ':¬∀i,ρ.1≠Cor K e i i:=hρ;push Not at hρ';obtain⟨k,hk⟩:=hρ';by_cases hσ:σ=0
 ·rw[hσ,zero_mul,G0,zero_mul]
 obtain⟨j,i,hR⟩:=σ.2;rw[idm ρ k hk];have hR':Q8 e k k ρ.1:=hk▸Q8.cor H k k;by_cases hki:i=k
 ·subst hki;have h1:σ*ρ=σ:=Subtype.ext (by rw[KH,hk];exact K6 H hR ((YF H).1 hσ))
  rw[h1,hR.ru H (mem σ hσ).1]
 ·have h1:σ*ρ=0:=by
   by_contra h;have h2:=Y4 H h;exact hki (JI H hR hR' (h2.2▸(YF H).1 h))
  rw[h1,G0,←hR.ru H (mem σ hσ).1,QA,H.orth _ _ hki,mul_zero]
theorem Lft.mk' [FiniteDimensional K A](H:RH K e){ζ:Q_S H}{z:A}{G:Q_S H→ A}(G0:G 0=0)
  (Gz:G ζ=z)(mem:∀ρ,ρ≠0→ G ρ∈ρ.1∧G ρ∉rd ρ.1)
  (idm:∀ρ i,ρ.1=Cor K e i i→ G ρ=e i)
  (mul:∀ρ σ,(YA H).N ρ→ (YA H).N σ→ ρ≠0→ σ≠0→ ∃ε:K,G ρ*G σ=G (ρ*σ)+ε•z) :
  Lft H ζ z G:=by
 refine⟨G0,Gz,mem,idm,fun ρ σ=>?_⟩;by_cases h1:(YA H).N ρ
 ·by_cases h2:(YA H).N σ
  ·by_cases h3:ρ=0
   ·exact⟨0,by rw[h3,zero_mul,G0,zero_mul,zero_smul,add_zero]⟩
   ·by_cases h4:σ=0
    ·exact⟨0,by rw[h4,mul_zero,G0,mul_zero,zero_smul,add_zero]⟩
    ·exact mul ρ σ h1 h2 h3 h4
  ·exact⟨0,by rw[U3 H G0 mem idm h2,zero_smul,add_zero]⟩
 ·exact⟨0,by rw[U2 H G0 mem idm h1,zero_smul,add_zero]⟩
theorem Z0 [FiniteDimensional K A](H:RH K e){T:Q_S H→ Prop}{θ ρ s:Q_S H}
  (hθ:(YA H).N θ)(hρ:ρ≠0)(h:Sh T θ ρ s) :
  s.1≤ ρ.1∧s.1≤ rd ρ.1:=by
 obtain⟨h0,u,a,v,-,rfl,rfl⟩:=h;have e1:u*θ*a*v=u*(θ*(a*v)):=by simp only[QA]
 rw[QA u a v]at hρ ⊢;rw[e1]at h0 ⊢;obtain⟨h1,h2⟩:=Y4 H hρ;obtain⟨h3,h4⟩:=Y4 H h0;obtain⟨h5,h6⟩:=Y4 H (QC h0);have h7:(u*(θ*(a*v))).1≤ u.1*radK K A*(a*v).1:=by
  rw[h4,h6,←QA];exact mul_le_mul' (mul_le_mul' le_rfl (Q_J H hθ)) le_rfl
 have h8:(u*(θ*(a*v))).1≤ (u*(a*v)).1:=h7.trans (h1.le.trans h2.ge);obtain⟨j,i,hR⟩:=(u*(a*v)).2;obtain⟨j',i',hR'⟩:=(u*(θ*(a*v))).2;have h9:Q8 e j i (u*(θ*(a*v))).1 :=⟨fun w hw=>hR.1 w (h8 hw),fun x w hw=>by
   obtain⟨w0,hw0,hne⟩:=(Submodule.ne_bot_iff _).1 ((YF H).1 h0);have e2:j=j':=by
    by_contra hh;apply hne;rw[←hR.lu H (h8 hw0),←hR'.lu H hw0,←QA,H.orth _ _ hh,zero_mul]
   have e3:i=i':=by
    by_contra hh;apply hne;rw[←hR'.ru H hw0,←hR.ru H (h8 hw0),QA,H.orth _ _ hh,mul_zero]
   subst e2;subst e3;exact hR'.2 x w hw⟩
 refine⟨h8,hR.Y7 H h9 fun h10=>?_⟩;exact(h1.trans_le (h2.ge.trans h10)).not_ge h7
end Lift
section Lift2
open Ray
variable {K A:Type} [Field K][Ring A][Algebra K A][FiniteDimensional K A]{n:ℕ}{e:Fin n→ A}
 {H:RH K e}{ζ:Q_S H}{z:A}{G:Q_S H→ A}
structure Soc (H:RH K e)(ζ:Q_S H)(z:A):Prop where
 z0:z≠0
 sp:ζ.1=Q4 K {z}
 l:∀x∈radK K A,x*z=0
 r:∀x∈radK K A,z*x=0
theorem Soc.mem (h:Soc H ζ z):z∈ζ.1:=h.sp▸QL z
theorem Soc.ne (h:Soc H ζ z):ζ≠0:=(YF H).2 fun h1=>h.z0 ((QI K).1 (h1▸h.mem))
theorem Soc.rd (h:Soc H ζ z):rd ζ.1=⊥:=by
 rw[eq_bot_iff,h.sp];refine sup_le (Submodule.mul_le.2 fun x hx y hy=>?_) (Submodule.mul_le.2 fun y hy x hx=>?_) <;>
 ·obtain⟨c,rfl⟩:=Submodule.mem_span_singleton.1 hy
  first
  | rw[QG,h.l x hx,smul_zero];exact zero_mem _
  | rw[QF,h.r x hx,smul_zero];exact zero_mem _
theorem Lft.J (h:Lft H ζ z G){ρ:Q_S H}(hρ:(YA H).N ρ):G ρ∈radK K A:=by
 by_cases h0:ρ=0
 ·rw[h0,h.G0];exact zero_mem _
 ·exact Q_J H hρ (h.mem ρ h0).1
theorem par (hz:Soc H ζ z){μ:Q_S H}(h1:z∈μ.1) :
  (YA H).Cdm ζ μ∧(YA H).Dmn ζ μ∧(μ≠ζ→ z∈rd μ.1):=by
 have h0:μ.1≠⊥:=fun h=>hz.z0 ((QI K).1 (h▸h1));have hle:ζ.1≤ μ.1:=by rw[hz.sp,Submodule.span_singleton_le_iff_mem];exact h1
 obtain⟨j,i,hR⟩:=μ.2;obtain⟨j',i',hR'⟩:=ζ.2;have e2:j=j':=by
  by_contra hh;apply hz.z0;rw[←hR.lu H h1,←hR'.lu H hz.mem,←QA,H.orth _ _ hh,zero_mul]
 have e3:i=i':=by
  by_contra hh;apply hz.z0;rw[←hR'.ru H hz.mem,←hR.ru H h1,QA,H.orth _ _ hh,mul_zero]
 subst e2;subst e3;refine⟨⟨⟨Cor K e j j,j,j,Q8.cor H j j⟩,fun h=>h j rfl,Subtype.ext ?_,Subtype.ext ?_⟩,⟨⟨Cor K e i i,i,i,Q8.cor H i i⟩,fun h=>h i rfl,Subtype.ext ?_,Subtype.ext ?_⟩,fun hne=>?_⟩
 ·exact KS H hR' ((YF H).1 hz.ne)
 ·exact KS H hR h0
 ·exact K6 H hR' ((YF H).1 hz.ne)
 ·exact K6 H hR h0
 ·exact hR.Y7 H hR' (fun h=>hne (Subtype.ext (le_antisymm h hle))) hz.mem
theorem Lft.par (h:Lft H ζ z G)(hz:Soc H ζ z){ρ σ:Q_S H}(h0:ρ*σ≠0)(h1:G ρ*G σ≠G (ρ*σ)) :
  z∈(ρ*σ).1:=by
 obtain⟨ε,hε⟩:=h.mul ρ σ;have h2:ε≠0:=fun h3=>h1 (by rw[hε,h3,zero_smul,add_zero])
 have h3:=h.mem ρ (QB h0);have h4:=h.mem σ (QC h0);have h5:=(TQ H h0 h3.1 h3.2 h4.1 h4.2).1;rw[hε]at h5;have h6:=(Submodule.add_mem_iff_right _ (h.mem _ h0).1).1 h5;exact(Submodule.smul_mem_iff _ h2).1 h6
theorem Lft.cob (h:Lft H ζ z G)(hz:Soc H ζ z)(κ:Q_S H→ K)
  (hκ:∀ρ,κ ρ≠0→ (YA H).N ρ∧ρ≠0∧ρ≠ζ∧z∈ρ.1) :
  Lft H ζ z (fun ρ=>G ρ+κ ρ•z) ∧∀ρ σ,(YA H).N ρ→ (YA H).N σ→ (G ρ+κ ρ•z)*(G σ+κ σ•z)=G ρ*G σ:=by
 have hp:∀ρ σ,(YA H).N ρ→ (YA H).N σ→ (G ρ+κ ρ•z)*(G σ+κ σ•z)=G ρ*G σ:=by
  intro ρ σ h1 h2;have h4:z*z=0∨κ ρ=0:=by
   by_cases h5:κ ρ=0
   ·exact Or.inr h5
   ·exact Or.inl (hz.l z (Q_J H (hκ ρ h5).1 (hκ ρ h5).2.2.2))
  rw[add_mul,mul_add,mul_add,QG,hz.l _ (h.J h1),QF,hz.r _ (h.J h2),smul_mul_smul_comm];rcases h4 with h4|h4 <;> simp[h4]
 have hk:∀ρ,¬((YA H).N ρ∧ρ≠0∧ρ≠ζ∧z∈ρ.1)→ κ ρ=0:=fun ρ h1=>by by_contra h2;exact h1 (hκ ρ h2)
 refine⟨Lft.mk' H ?_ ?_ ?_ ?_ ?_,hp⟩
 ·change G 0+κ 0•z=0;rw[hk 0 (fun h1=>h1.2.1 rfl),h.G0,zero_smul,add_zero]
 ·change G ζ+κ ζ•z=z;rw[hk ζ (fun h1=>h1.2.2.1 rfl),h.Gz,zero_smul,add_zero]
 ·intro ρ hρ;by_cases h1:κ ρ=0
  ·change G ρ+κ ρ•z∈_∧G ρ+κ ρ•z∉_;rw[h1,zero_smul,add_zero];exact h.mem ρ hρ
  ·obtain⟨-,-,h3,h4⟩:=hκ ρ h1;refine⟨add_mem (h.mem ρ hρ).1 (QJ _ _ h4),fun h5=>(h.mem ρ hρ).2 ?_⟩;exact(Submodule.add_mem_iff_left _ (QJ _ _ ((_root_.Burn.par hz h4).2.2 h3))).1 h5
 ·intro ρ i hi;change G ρ+κ ρ•z=e i;rw[hk ρ (fun h1=>h1.1 i hi),h.idm ρ i hi,zero_smul,add_zero]
 ·intro ρ σ h1 h2 _ _;obtain⟨ε,hε⟩:=h.mul ρ σ;refine⟨ε - κ (ρ*σ),?_⟩;change (G ρ+κ ρ•z)*(G σ+κ σ•z)=G (ρ*σ)+κ (ρ*σ)•z+(ε - κ (ρ*σ))•z;rw[hp ρ σ h1 h2,hε];module
theorem Lft.link (h:Lft H ζ z G)(hz:Soc H ζ z){p q:Q_S H × Q_S H}(hl:(YA H).YD p q) :
  G p.1*G p.2=G q.1*G q.2:=by
 induction hl with
 | rel p q h1 =>
  obtain⟨a,b,c,ha,hb,hc,rfl,rfl⟩:=h1;obtain⟨ε,hε⟩:=h.mul a b;obtain⟨ε',hε'⟩:=h.mul b c;have h1:G a*(G b*G c)=G a*G (b*c):=by rw[hε',mul_add,QG,hz.l _ (h.J ha),smul_zero,add_zero]
  have h2:(G a*G b)*G c=G (a*b)*G c:=by rw[hε,add_mul,QF,hz.r _ (h.J hc),smul_zero,add_zero]
  change G a*G (b*c)=G (a*b)*G c;rw[←h1,←h2,QA]
 | refl _=>rfl
 | symm _ _ _ h1=>exact h1.symm
 | trans _ _ _ _ _ h1 h2=>exact h1.trans h2
theorem Lft.shift (h:Lft H ζ z G)(hz:Soc H ζ z){T:Q_S H→ Prop}{θ ρ₀ σ₀:Q_S H}
  (hs:YW (YA H) ζ T θ ρ₀ σ₀)
  (h0:∀ρ σ,(YA H).N ρ→ (YA H).N σ→ ρ≠0→ σ≠0→ ρ*σ=0 → ¬((YA H).Q9 ρ∧(YA H).Q9 σ)→ G ρ*G σ=0) (c:K) :
  Lft H ζ z (fun ρ=>G ρ - c•G (shf T θ ρ)) ∧(∀ρ σ,(YA H).N ρ→ (YA H).N σ→ ρ≠0→ σ≠0 → (G ρ - c•G (shf T θ ρ))*(G σ - c•G (shf T θ σ)) =
    G ρ*G σ - c•(G (shf T θ ρ)*G σ) - c•(G ρ*G (shf T θ σ))) ∧(∀ρ σ,(YA H).N σ→ σ≠0→ shf T θ ρ*σ=0→ G (shf T θ ρ)*G σ=0) ∧(∀ρ σ,(YA H).N ρ→ ρ≠0→ ρ*shf T θ σ=0→ G ρ*G (shf T θ σ)=0):=by
 have hl:∀ρ σ,(YA H).N σ→ σ≠0→ shf T θ ρ*σ=0→ G (shf T θ ρ)*G σ=0:=by
  intro ρ σ h1 h2 h3;by_cases h4:shf T θ ρ=0
  ·rw[h4,h.G0,zero_mul]
  ·have h5:=hs.N2 (JQ h4).2;exact h0 _ _ h5.1 h1 h4 h2 h3 fun h6=>h5.2 h6.1
 have hr:∀ρ σ,(YA H).N ρ→ ρ≠0→ ρ*shf T θ σ=0→ G ρ*G (shf T θ σ)=0:=by
  intro ρ σ h1 h2 h3;by_cases h4:shf T θ σ=0
  ·rw[h4,h.G0,mul_zero]
  ·have h5:=hs.N2 (JQ h4).2;exact h0 _ _ h1 h5.1 h2 h4 h3 fun h6=>h5.2 h6.2
 have hp:∀ρ σ,(YA H).N ρ→ (YA H).N σ→ ρ≠0→ σ≠0 → (G ρ - c•G (shf T θ ρ))*(G σ - c•G (shf T θ σ)) =
    G ρ*G σ - c•(G (shf T θ ρ)*G σ) - c•(G ρ*G (shf T θ σ)):=by
  intro ρ σ _ _ h3 h4;have h5:G (shf T θ ρ)*G (shf T θ σ)=0:=by
   by_cases h6:shf T θ ρ=0
   ·rw[h6,h.G0,zero_mul]
   ·exact hr _ σ (hs.N2 (JQ h6).2).1 h6 (hs.tt h3 h4)
  rw[sub_mul,mul_sub,mul_sub,QG,QG,QF,QF,h5]
  module
 have hin:∀ρ,ρ≠0→ G (shf T θ ρ)∈ρ.1∧G (shf T θ ρ)∈rd ρ.1:=by
  intro ρ hρ;by_cases h1:shf T θ ρ=0
  ·rw[h1,h.G0];exact⟨zero_mem _,zero_mem _⟩
  ·have h2:=Z0 H hs.nθ hρ (JQ h1).2;exact⟨h2.1 (h.mem _ h1).1,h2.2 (h.mem _ h1).1⟩
 refine⟨Lft.mk' H ?_ ?_ ?_ ?_ ?_,hp,hl,hr⟩
 ·change G 0 - c•G (shf T θ 0)=0;rw[KV,h.G0,smul_zero,sub_zero]
 ·change G ζ - c•G (shf T θ ζ)=z;have h1:=(hin ζ hz.ne).2;rw[hz.rd]at h1;rw[(QI K).1 h1,smul_zero,sub_zero,h.Gz]
 ·intro ρ hρ;refine⟨sub_mem (h.mem ρ hρ).1 (QJ _ _ (hin ρ hρ).1),fun h5=>(h.mem ρ hρ).2 ?_⟩;exact(Submodule.sub_mem_iff_left _ (QJ _ _ (hin ρ hρ).2)).1 h5
 ·intro ρ i hi;change G ρ - c•G (shf T θ ρ)=e i;have h1:shf T θ ρ=0:=by
   by_contra h2;exact hs.N1 (JQ h2).1 (JQ h2).2 i hi
  rw[h1,h.G0,smul_zero,sub_zero,h.idm ρ i hi]
 ·intro ρ σ h1 h2 h3 h4;change ∃ε:K,(G ρ - c•G (shf T θ ρ))*(G σ - c•G (shf T θ σ)) =
   G (ρ*σ) - c•G (shf T θ (ρ*σ))+ε•z
  rw[hp ρ σ h1 h2 h3 h4];obtain⟨ε,hε⟩:=h.mul ρ σ;obtain⟨ε₁,hε₁⟩:=h.mul (shf T θ ρ) σ;obtain⟨ε₂,hε₂⟩:=h.mul ρ (shf T θ σ);rw[hε,hε₁,hε₂];rcases hs.cases h1 h2 h3 h4 with⟨h5,h6⟩|⟨h5,h6⟩|⟨rfl,rfl⟩
  ·rw[h5,h6,h.G0];exact⟨ε - c*ε₁ - c*ε₂,by module⟩
  ·rw[h5,h6,h.G0];exact⟨ε - c*ε₁ - c*ε₂,by module⟩
  ·by_cases h5:ρ*σ=0
   ·rw[h5,KV,h.G0];rcases hs.m0 h5 h3 h4 with⟨h6,h7⟩|⟨h6,h7⟩ <;>
    ·rw[h6,h7,h.G0,h.Gz];exact⟨ε - c*ε₁ - c*ε₂ - c,by module⟩
   ·obtain⟨h6,h7,h8⟩:=hs.m1 h5;rw[h6,h7,h8,h.G0,h.Gz];exact⟨ε - c*ε₁ - c*ε₂+c,by module⟩
theorem Lft.coef (h:Lft H ζ z G)(hz:Soc H ζ z){ρ σ:Q_S H}(h1:ρ*σ=ζ) :
  ∃κ:K,κ≠0∧G ρ*G σ=κ•z:=by
 have h0:ρ*σ≠0:=h1▸hz.ne;have h3:=h.mem ρ (QB h0);have h4:=h.mem σ (QC h0);have h5:=(TQ H h0 h3.1 h3.2 h4.1 h4.2).2;obtain⟨ε,hε⟩:=h.mul ρ σ;rw[h1,h.Gz]at hε;refine⟨1+ε,fun h6=>h5 ?_,by rw[hε];module⟩
 have h8:(1+ε)•z=0:=by rw[h6,zero_smul]
 have h7:G ρ*G σ=0:=by rw[hε,←h8];module
 rw[h7];exact zero_mem _
theorem Lft.kill (h:Lft H ζ z G)(hz:Soc H ζ z)
  (h0:∀ρ σ,(YA H).N ρ→ (YA H).N σ→ ρ≠0→ σ≠0→ ρ*σ=0 → ¬((YA H).Q9 ρ∧(YA H).Q9 σ)→ G ρ*G σ=0) {β α:Q_S H}
  (hβ:β≠0)(hα:α≠0)(hβα:β*α=0)(hNβ:(YA H).N β)(hNα:(YA H).N α)
  {T:Q_S H→ Prop}{θ:Q_S H}(hs:YW (YA H) ζ T θ β α) :
  ∃G',Lft H ζ z G'∧∀ρ σ,(YA H).N ρ→ (YA H).N σ→ ρ≠0→ σ≠0→ ρ*σ=0 → G' ρ*G' σ≠0→ G ρ*G σ≠0∧(ρ,σ)≠(β,α):=by
 obtain⟨ε,hε⟩:=h.mul β α;rw[hβα,h.G0,zero_add]at hε;obtain⟨-,-,hl,hr⟩:=h.shift hz hs h0 0;have key:∃κ:K,κ≠0∧G (shf T θ β)*G α+G β*G (shf T θ α)=κ•z:=by
  rcases hs.m0 hβα hβ hα with⟨h1,h2⟩|⟨h1,h2⟩
  ·obtain⟨κ,h3,h4⟩:=h.coef hz h1;exact⟨κ,h3,by rw[h4,hr β α hNβ hβ h2,add_zero]⟩
  ·obtain⟨κ,h3,h4⟩:=h.coef hz h2;exact⟨κ,h3,by rw[h4,hl β α hNα hα h1,zero_add]⟩
 obtain⟨κ,hκ,hk⟩:=key;obtain⟨h1,h2,-,-⟩:=h.shift hz hs h0 (ε / κ);refine⟨_,h1,fun ρ σ h3 h4 h5 h6 h7 h8=>?_⟩;have h9:=h2 ρ σ h3 h4 h5 h6;have h10:¬(ρ=β∧σ=α):=by
  rintro⟨rfl,rfl⟩;apply h8;change (G ρ - _•G (shf T θ ρ))*(G σ - _•G (shf T θ σ))=0;rw[h9,sub_sub,←smul_add,hk,hε,smul_smul,div_mul_cancel₀ _ hκ,sub_self]
 refine⟨?_,fun h11=>h10 (Prod.mk.inj h11)⟩;have h11:shf T θ ρ*σ=0∧ρ*shf T θ σ=0:=by
  rcases hs.cases h3 h4 h5 h6 with⟨h11,h12⟩|⟨h11,h12⟩|h11
  ·rw[h7,KV]at h11;exact⟨h11.symm,h12⟩
  ·rw[h7,KV]at h11;exact⟨h12,h11.symm⟩
  ·exact absurd h11 h10
 intro h12;apply h8;change (G ρ - _•G (shf T θ ρ))*(G σ - _•G (shf T θ σ))=0;rw[h9,hl ρ σ h4 h6 h11.1,hr ρ σ h3 h5 h11.2,h12,smul_zero,sub_zero,sub_zero]
theorem Lft.same (h:Lft H ζ z G)(hz:Soc H ζ z)
  (heq:∀a c b d,(YA H).N a→ (YA H).N c→ (YA H).N b→ (YA H).N d→ a*c≠0 → a*c≠ζ→ a*c=b*d→ G a*G c=G b*G d) :
  ∃G',Lft H ζ z G'∧(∀ρ σ,(YA H).N ρ→ (YA H).N σ→ G' ρ*G' σ=G ρ*G σ) ∧∀ρ σ,(YA H).N ρ→ (YA H).N σ→ ρ*σ≠0→ ρ*σ≠ζ→ G' ρ*G' σ=G' (ρ*σ):=by
 have h1:∀μ:Q_S H,∃k:K,(k≠0→ (YA H).N μ∧μ≠0∧μ≠ζ∧z∈μ.1) ∧∀ρ σ,(YA H).N ρ→ (YA H).N σ→ ρ*σ=μ→ μ≠0→ μ≠ζ→ G ρ*G σ=G μ+k•z:=by
  intro μ;by_cases h2:∃a c,(YA H).N a∧(YA H).N c∧a*c=μ∧μ≠0∧μ≠ζ∧G a*G c≠G μ
  ·obtain⟨a,c,h3,h4,rfl,h5,h6,h7⟩:=h2;obtain⟨ε,hε⟩:=h.mul a c;refine⟨ε,fun _=>⟨(YA H).N_mul h3 h4 h5,h5,h6,h.par hz h5 h7⟩,fun ρ σ h8 h9 h10 _ _=>?_⟩;rw[←hε];exact(heq a c ρ σ h3 h4 h8 h9 h5 h6 h10.symm).symm
  ·refine⟨0,fun h3=>absurd rfl h3,fun ρ σ h3 h4 h5 h6 h7=>?_⟩;rw[zero_smul,add_zero];by_contra h8;exact h2 ⟨ρ,σ,h3,h4,h5,h6,h7,h8⟩
 choose κ hκ hk using h1;obtain⟨h2,h3⟩:=h.cob hz κ hκ;exact⟨_,h2,h3,fun ρ σ h4 h5 h6 h7=>(h3 ρ σ h4 h5).trans (hk _ ρ σ h4 h5 rfl h6 h7)⟩
theorem Lft.contour (h:Lft H ζ z G)(hz:Soc H ζ z)
  (h0:∀ρ σ,(YA H).N ρ→ (YA H).N σ→ ρ≠0→ σ≠0→ ρ*σ=0→ G ρ*G σ=0)
  (hT2:T2 (YA H) (fun a=>a≠0∧a≠ζ))(hU:Uni (YA H) (fun a=>a≠0∧a≠ζ)) :
  ∃G',Lft H ζ z G' ∧(∀ρ σ,(YA H).N ρ→ (YA H).N σ→ ρ≠0→ σ≠0→ ρ*σ=0→ G' ρ*G' σ=0) ∧∀ρ σ,(YA H).N ρ→ (YA H).N σ→ ρ*σ≠0→ ρ*σ≠ζ→ G' ρ*G' σ=G' (ρ*σ):=by
 by_cases heq:∀a c b d,(YA H).N a→ (YA H).N c→ (YA H).N b→ (YA H).N d→ a*c≠0 → a*c≠ζ→ a*c=b*d→ G a*G c=G b*G d
 ·obtain⟨G',h1,h2,h3⟩:=h.same hz heq;exact⟨G',h1,fun ρ σ h4 h5 h6 h7 h8=>(h2 ρ σ h4 h5).trans (h0 ρ σ h4 h5 h6 h7 h8),h3⟩
 push Not at heq;obtain⟨a,c,b,d,ha,hc,hb,hd,hμ0,hμζ,hμ,hne⟩:=heq;have hV:¬(ζ≠0∧ζ≠ζ):=fun h1=>h1.2 rfl;have hzμ:z∈(a*c).1:=by
  by_cases h1:G a*G c=G (a*c)
  ·rw[hμ];exact h.par hz (hμ▸hμ0) (fun h2=>hne (by rw[h1,h2,hμ]))
  ·exact h.par hz hμ0 h1
 obtain⟨hC,hD,-⟩:=_root_.Burn.par hz hzμ;have hnl:¬(YA H).YD (a,c) (b,d):=fun h1=>hne (h.link hz h1);have huni:=hU ζ (a*c) a c b d hz.ne hV ⟨hμ0,hμζ⟩ hC hD ha hb hc hd rfl hμ.symm hnl;obtain⟨α,γ,β,δ,T,θ,hα,hγ,hβ,hδ,e1,e2,hs,hcov⟩ :=hT2 ζ (a*c) a c b d hz.ne hV ⟨hμ0,hμζ⟩ hC hD ha hb hc hd rfl hμ.symm hnl
 generalize a*c=μ at *
 have hα0:α≠0:=fun h1=>hμ0 (by rw[←e1,h1,zero_mul])
 have hγ0:γ≠0:=fun h1=>hμ0 (by rw[←e1,h1,mul_zero])
 have hβ0:β≠0:=fun h1=>hμ0 (by rw[←e2,h1,zero_mul])
 have hδ0:δ≠0:=fun h1=>hμ0 (by rw[←e2,h1,mul_zero])
 have h0':∀ρ σ,(YA H).N ρ→ (YA H).N σ→ ρ≠0→ σ≠0→ ρ*σ=0 → ¬((YA H).Q9 ρ∧(YA H).Q9 σ)→ G ρ*G σ=0 :=fun ρ σ h1 h2 h3 h4 h5 _=>h0 ρ σ h1 h2 h3 h4 h5;obtain⟨-,-,hl,hr⟩:=h.shift hz hs h0' 0;obtain⟨m1,m2,m3⟩:=hs.m1 (e2▸hμ0);obtain⟨ε₁,hε₁⟩:=h.mul α γ;obtain⟨ε₂,hε₂⟩:=h.mul β δ;have hcase:¬(α=β∧γ=δ)→ ∃κ:K,κ≠0∧G (shf T θ α)*G γ+G α*G (shf T θ γ)=κ•z:=by
  intro h1;rcases hs.cases hα hγ hα0 hγ0 with⟨h2,h3⟩|⟨h2,h3⟩|h2
  ·rw[e1,←e2,m1]at h2;obtain⟨κ,h4,h5⟩:=h.coef hz h2.symm;exact⟨κ,h4,by rw[h5,hr α γ hα hα0 h3,add_zero]⟩
  ·rw[e1,←e2,m1]at h2;obtain⟨κ,h4,h5⟩:=h.coef hz h2.symm;exact⟨κ,h4,by rw[h5,hl α γ hγ hγ0 h3,zero_add]⟩
  ·exact absurd h2 h1
 obtain⟨c',hc'⟩:∃c':K,G α*G γ - c'•(G (shf T θ α)*G γ) - c'•(G α*G (shf T θ γ)) =
   G β*G δ:=by
  by_cases h1:α=β∧γ=δ
  ·obtain⟨rfl,rfl⟩:=h1;exact⟨0,by simp⟩
  ·obtain⟨κ,h4,h5⟩:=hcase h1;refine⟨(ε₁ - ε₂) / κ,?_⟩;rw[sub_sub,←smul_add,h5,smul_smul,div_mul_cancel₀ _ h4,hε₁,hε₂,e1,e2]
   module
 obtain⟨h1,h2,-,-⟩:=h.shift hz hs h0' c';have hv:∀p q,(YA H).N p→ (YA H).N q→ p*q=μ → (G p - c'•G (shf T θ p))*(G q - c'•G (shf T θ q))=G β*G δ:=by
  intro p q hp hq hpq;rcases hcov p q hp hq hpq with h3|⟨rfl,rfl⟩
  ·have h4:=h1.link hz h3;change (G p - c'•G (shf T θ p))*(G q - c'•G (shf T θ q)) =
    (G α - c'•G (shf T θ α))*(G γ - c'•G (shf T θ γ))at h4
   rw[h4,h2 α γ hα hγ hα0 hγ0,hc']
  ·rw[h2 p q hβ hδ hβ0 hδ0,hl p q hδ hδ0 m2,hr p q hβ hβ0 m3,smul_zero,sub_zero,sub_zero]
 obtain⟨G',h3,h4,h5⟩:=h1.same hz (by
  intro a c b d ha hc hb hd h6 h7 h8;by_contra h9;have h10:z∈(a*c).1:=by
   by_cases h11:(G a - c'•G (shf T θ a))*(G c - c'•G (shf T θ c))=G (a*c) - c'•G (shf T θ (a*c))
   ·rw[h8];exact h1.par hz (h8▸h6) (fun h12=>h9 (h11.trans (by rw[h8];exact h12.symm)))
   ·exact h1.par hz h6 h11
  obtain⟨h11,h12,-⟩:=_root_.Burn.par hz h10;have h13:=huni (a*c) ⟨h6,h7⟩ ((YA H).N_mul ha hc h6) h11 h12;exact h9 ((hv a c ha hc h13).trans (hv b d hb hd (h8▸h13)).symm))
 refine⟨G',h3,fun ρ σ h6 h7 h8 h9 h10=>(h4 ρ σ h6 h7).trans ?_,h5⟩;refine(h2 ρ σ h6 h7 h8 h9).trans ?_;have h11:shf T θ ρ*σ=0∧ρ*shf T θ σ=0:=by
  rcases hs.cases h6 h7 h8 h9 with⟨h11,h12⟩|⟨h11,h12⟩|⟨rfl,rfl⟩
  ·rw[h10,KV]at h11;exact⟨h11.symm,h12⟩
  ·rw[h10,KV]at h11;exact⟨h12,h11.symm⟩
  ·exact absurd (e2.symm.trans h10) hμ0
 rw[hl ρ σ h7 h9 h11.1,hr ρ σ h6 h8 h11.2,h0 ρ σ h6 h7 h8 h9 h10,smul_zero,sub_zero,sub_zero]
theorem radl (H:RH K e){j l:Fin n}{W:Submodule K A}{g:A}(hW:Q8 e j l W)(hg:g∈W)
  (hg':g∉rd W)(q:A)(hq:e j*q*g∈rd W):∃r∈radK K A,e j*q*g=r*g:=by
 obtain⟨c,hc⟩:=H.loc j q;have h7:e j*q*g=(e j*q*e j)*g:=by rw[QA (e j*q) (e j) g,hW.lu H hg]
 have h8:(e j*q*e j)*g=c•g+(e j*q*e j - c•e j)*g:=by rw[sub_mul,QF,hW.lu H hg];abel
 have h9:c=0:=by
  by_contra h9;apply hg';rw[h7,h8]at hq;have hc':e j*q*e j - c•e j∈radK K A:=hc;have k1:(e j*q*e j - c•e j)*g∈rd W:=QH (QD hc' hg);have k2:=sub_mem hq k1;rw[add_sub_cancel_right]at k2;exact(Submodule.smul_mem_iff _ h9).1 k2
 rw[h9,zero_smul,zero_add]at h8;exact⟨_,hc,by rw[h9,zero_smul,sub_zero];exact h7⟩
theorem radr (H:RH K e){j l:Fin n}{W:Submodule K A}{g:A}(hW:Q8 e j l W)(hg:g∈W)
  (hg':g∉rd W)(q:A)(hq:g*q*e l∈rd W):∃r∈radK K A,g*q*e l=g*r:=by
 obtain⟨c,hc⟩:=H.loc l q;have h7:g*q*e l=g*(e l*q*e l):=by rw[QA (e l),←QA g (e l),hW.ru H hg,QA]
 have h8:g*(e l*q*e l)=c•g+g*(e l*q*e l - c•e l):=by rw[mul_sub,QG,hW.ru H hg];abel
 have h9:c=0:=by
  by_contra h9;apply hg';rw[h7,h8]at hq;have hc':e l*q*e l - c•e l∈radK K A:=hc;have k1:g*(e l*q*e l - c•e l)∈rd W:=QK (QD hg hc');have k2:=sub_mem hq k1;rw[add_sub_cancel_right]at k2;exact(Submodule.smul_mem_iff _ h9).1 k2
 exact⟨_,hc,by rw[h9,zero_smul,sub_zero];exact h7⟩
theorem TD (H:RH K e){j l i:Fin n}{U V:Submodule K A}{u v:A}(hU:Q8 e j l U)
  (hV:Q8 e l i V)(hu:u∈U)(hu':u∉rd U)(hv:v∈V)(hv':v∉rd V)
  (h:∀x∈radK K A,u*x*v=0):U*radK K A*V=⊥:=by
 have h1:Q4 K {u}*radK K A*Q4 K {v}=⊥:=by
  rw[eq_bot_iff,Submodule.mul_le];intro m hm y hy;obtain⟨c,rfl⟩:=Submodule.mem_span_singleton.1 hy;refine Submodule.mul_induction_on hm (fun a ha x hx=>?_) fun a b ha hb=>?_
  ·obtain⟨c',rfl⟩:=Submodule.mem_span_singleton.1 ha;rw[QF,QG,QF,h x hx,smul_zero,smul_zero];exact zero_mem _
  ·rw[add_mul];exact add_mem ha hb
 have h2:Cor K e l l*radK K A*Cor K e l l≤ radK K A :=Submodule.mul_le.2 fun m hm y _=>JA ((Submodule.mul_le.2 fun a _ x hx=>JJ hx) hm);rw[eq_bot_iff]
 calc U*radK K A*V≤ (Cor K e j j*Q4 K {u}*Cor K e l l)*radK K A *
    (Cor K e l l*Q4 K {v}*Cor K e i i) :=mul_le_mul' (mul_le_mul' (PZ H hU hu hu') le_rfl) (PZ H hV hv hv')
  _=Cor K e j j*(Q4 K {u}*(Cor K e l l*radK K A*Cor K e l l)*Q4 K {v}) *
    Cor K e i i:=by simp only[QA]
  _≤ Cor K e j j*(Q4 K {u}*radK K A*Q4 K {v})*Cor K e i i :=mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl h2) le_rfl)) le_rfl
  _=⊥:=by rw[h1,Submodule.mul_bot,Submodule.bot_mul]
theorem V4 (H:RH K e){j l i:Fin n}{U V:Submodule K A}{u v:A}(hU:Q8 e j l U)
  (hV:Q8 e l i V)(hu:u∈U)(hu':u∉rd U)(hv:v∈V)(hv':v∉rd V)
  (hl:∀x∈radK K A,x*(u*v)=0)(hr:∀x∈radK K A,u*v*x=0)(h0:U*radK K A*V≠⊥) :
  (∀w∈U,∃q,w=u*q*e l)∧∀w∈V,∃q,w=e l*q*v:=by
 have hU0:Cor K e j l≠⊥:=fun h=>h0 (by
  have h1:U=⊥:=le_bot_iff.1 (by rw[←h];exact hU.J9)
  rw[h1,Submodule.bot_mul,Submodule.bot_mul])
 have hV0:Cor K e l i≠⊥:=fun h=>h0 (by
  have h1:V=⊥:=le_bot_iff.1 (by rw[←h];exact hV.J9)
  rw[h1,Submodule.mul_bot])
 constructor
 ·obtain⟨p,hp,hp1|hp1⟩:=NV H j l hU0
  ·exact N4 H hp hp1 hU hu hu'
  exfalso;have h7:=N5 H hp hp1 hU hu hu';refine h0 (TD H hU hV hu hu' hv hv' fun x hx=>?_);obtain⟨q,hq⟩:=h7 _ (hU.2 x _ hu).2;obtain⟨r,hr,h10⟩:=radl H hU hu hu' q (by rw[←hq,QA];exact QK (QD hu (JA hx)))
  have h11:u*x*v=(u*x*e l)*v:=by rw[QA (u*x),hV.lu H hv]
  rw[h11,hq,h10,QA,hl r hr]
 ·obtain⟨p,hp,hp1|hp1⟩:=NV H l i hV0
  ·exfalso;have h7:=N4 H hp hp1 hV hv hv';refine h0 (TD H hU hV hu hu' hv hv' fun x hx=>?_);obtain⟨q,hq⟩:=h7 _ (hV.2 x _ hv).1;obtain⟨r,hr',h10⟩:=radr H hV hv hv' q (by rw[←hq];exact QH (QD (JJ hx) hv))
   have h11:u*x*v=u*(e l*x*v):=by rw[QA (e l),←QA u (e l),hU.ru H hu,QA]
   rw[h11,hq,h10,←QA,hr r hr']
  ·exact N5 H hp hp1 hV hv hv'
def Phi (K:Type){A:Type} [Field K][Ring A][Algebra K A](u v:A):A →ₗ[K] A :=(Q6 K u).comp (Q7 K v)
omit [FiniteDimensional K A] in
theorem P2 (u v x:A):Phi K u v x=u*x*v:=(QA u x v).symm
omit [FiniteDimensional K A] in
theorem LQ (H:RH K e)(l:Fin n){x:A}(hx:x∈radK K A) :
  e l*x*e l∈Cor K e l l⊓radK K A:=by
 refine⟨?_,JA (JJ hx)⟩;change e l*(e l*x*e l)*e l=e l*x*e l;rw[QA (e l) x,←QA (e l) (e l),H.id,QA,QA x,H.id]
omit [FiniteDimensional K A] in
theorem UB {j l i:Fin n}{U V X Y:Submodule K A}{u v:A}
  (uu:u*e l=u)(vv:e l*v=v)(pU:∀w∈U,∃q,w=u*q*e l)
  (pV:∀w∈V,∃q,w=e l*q*v)(hY:Q8 e l l Y)(hXY:∀x∈X,e l*x*e l∈Y) :
  U*X*V≤ Y.map (Phi K u v):=by
 rw[Submodule.mul_le];intro m hm y hy;obtain⟨q',rfl⟩:=pV y hy;refine Submodule.mul_induction_on hm (fun a ha x hx=>?_) fun a b ha hb=>?_
 ·obtain⟨q,rfl⟩:=pU a ha;refine⟨e l*q*(e l*x*e l)*q'*e l,(hY.2 q' _ (hY.2 q _ (hXY x hx)).1).2,?_⟩;rw[P2];have e1:u*(e l*q*(e l*x*e l)*q'*e l)*v=(u*e l)*q*(e l*x*e l)*q'*(e l*v):=by simp only[QA]
  rw[e1,uu,vv];simp only[QA]
 ·rw[add_mul];exact add_mem ha hb
omit [FiniteDimensional K A] in
theorem PB {U V X:Submodule K A}{u v:A}(hu:u∈U)(hv:v∈V):X.map (Phi K u v)≤ U*X*V:=by
 rintro _ ⟨x,hx,rfl⟩;rw[P2];exact QD (QD hu hx) hv
omit [FiniteDimensional K A] in
theorem QAE (H:RH K e){j l i:Fin n}{U τ:Submodule K A}(hU:Q8 e j l U)(hτ:Q8 e l i τ) :
  U*radK K A*τ≤ U*((Cor K e l l⊓radK K A)*τ):=by
 rw[QA,Submodule.mul_le];intro a ha m hm;refine Submodule.mul_induction_on hm (fun x hx y hy=>?_) fun a b ha hb=>?_
 ·have e1:a*(x*y)=a*((e l*x*e l)*y):=by
   rw[QA (e l*x),hτ.lu H hy,QA (e l),←QA a (e l),hU.ru H ha]
  rw[e1];exact QD ha (QD (LQ H l hx) hy)
 ·rw[mul_add];exact add_mem ha hb
omit [FiniteDimensional K A] in
theorem QAF (H:RH K e){j l i:Fin n}{V τ:Submodule K A}(hV:Q8 e l i V)(hτ:Q8 e j l τ) :
  τ*radK K A*V≤ (τ*(Cor K e l l⊓radK K A))*V:=by
 rw[Submodule.mul_le];intro m hm b hb;refine Submodule.mul_induction_on hm (fun y hy x hx=>?_) fun a b ha hb=>?_
 ·have e1:y*x*b=y*(e l*x*e l)*b:=by
   rw[QA y (e l*x*e l),QA (e l*x),hV.lu H hb,QA (e l),←QA y (e l),hτ.ru H hy,QA]
  rw[e1];exact QD (QD hy (LQ H l hx)) hb
 ·rw[add_mul];exact add_mem ha hb
omit [FiniteDimensional K A] in
theorem X7 (H:RH K e){l:Fin n}{τ:Submodule K A}(hτ:Q8 e l l τ){x:A}(hx:x∈τ)
  (hxr:x∈rd τ):∃a∈(Cor K e l l⊓radK K A)*τ,∃b∈τ*(Cor K e l l⊓radK K A),x=a+b:=by
 obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.1 hxr;refine⟨e l*a*e l,?_,e l*b*e l,?_,?_⟩
 ·refine Submodule.mul_induction_on ha (fun s hs y hy=>?_) fun a b ha hb=>?_
  ·have e1:e l*(s*y)*e l=(e l*s*e l)*y:=by
    rw[QA (e l*s),hτ.lu H hy,←QA (e l) s y,QA (e l*s),hτ.ru H hy]
   rw[e1];exact QD (LQ H l hs) hy
  ·rw[mul_add,add_mul];exact add_mem ha hb
 ·refine Submodule.mul_induction_on hb (fun y hy s hs=>?_) fun a b ha hb=>?_
  ·have e1:e l*(y*s)*e l=y*(e l*s*e l):=by
    rw[←QA (e l) y,hτ.lu H hy,QA (e l) s,←QA y (e l),hτ.ru H hy,QA]
   rw[e1];exact QD hy (LQ H l hs)
  ·rw[mul_add,add_mul];exact add_mem ha hb
 ·rw[←add_mul,←mul_add];exact(hτ.1 _ hx).symm
theorem W4 (H:RH K e){l:Fin n}{z u v:A}(hz:z≠0)
  (h:z∈(Cor K e l l⊓radK K A).map (Phi K u v)) :
  ∃τ,Q8 e l l τ∧τ≤ radK K A∧z∈τ.map (Phi K u v) ∧z∉((Cor K e l l⊓radK K A)*τ).map (Phi K u v) ∧z∉(τ*(Cor K e l l⊓radK K A)).map (Phi K u v):=by
 classical
 have hSr:Q8 e l l (Cor K e l l⊓radK K A):=KA H l l;have hex:∃k,∃X,Q8 e l l X∧X≤ radK K A∧z∈X.map (Phi K u v)∧Q0 K X=k :=⟨_,_,hSr,inf_le_right,h,rfl⟩;obtain⟨τ,hτ,hτJ,hτz,hτk⟩:=Nat.find_spec hex;have hmin:∀X,Q8 e l l X→ X≤ τ→ z∈X.map (Phi K u v)→ X=τ:=fun X hX hXτ hXz =>
  Submodule.eq_of_le_of_finrank_le hXτ
   (hτk.trans_le (Nat.find_min' hex ⟨X,hX,hXτ.trans hτJ,hXz,rfl⟩))
 have hτ0:τ≠⊥:=fun h7=>hz (by rw[h7,Submodule.map_bot]at hτz;exact(QI K).1 hτz)
 refine⟨τ,hτ,hτJ,hτz,fun h7=>hτ0 (nak ?_),fun h7=>hτ0 (nak ?_)⟩
 ·have h8:=hmin _ (hSr.mul H hτ) (Submodule.mul_le.2 fun s hs x hx=>by
   rw[←hSr.lu H hs];exact(hτ.2 s x hx).1) h7
  have h9:(Cor K e l l⊓radK K A)*τ≤ rd τ:=le_sup_of_le_left (mul_le_mul' inf_le_right le_rfl);rwa [h8]at h9
 ·have h8:=hmin _ (hτ.mul H hSr) (Submodule.mul_le.2 fun x hx s hs=>by
   rw[←hSr.ru H hs,←QA];exact(hτ.2 s x hx).2) h7
  have h9:τ*(Cor K e l l⊓radK K A)≤ rd τ:=le_sup_of_le_right (mul_le_mul' le_rfl inf_le_right);rwa [h8]at h9
theorem WE (H:RH K e){j l i:Fin n}{U V τ:Submodule K A}{u v z:A}(hU:Q8 e j l U)
  (hV:Q8 e l i V)(hu:u∈U)(hv:v∈V)(hz:z≠0)(hζ:Q8 e j i (Q4 K {z}))
  (hle:∀X,Q8 e l l X→ U*X*V≤ X.map (Phi K u v))
  (hτ:Q8 e l l τ)(hτz:z∈τ.map (Phi K u v))
  (n1:z∉((Cor K e l l⊓radK K A)*τ).map (Phi K u v))
  (n2:z∉(τ*(Cor K e l l⊓radK K A)).map (Phi K u v)):U*τ*V=Q4 K {z}:=by
 have hzero:∀X,Q8 e l l X→ z∉X.map (Phi K u v)→ ∀x∈X,Phi K u v x=0:=by
  intro X hX hXz x hx;have h7:U*X*V≤ Q4 K {z} :=((hU.J0 H hV X).chain H hζ).resolve_right fun h8 =>
    hXz (hle X hX (h8 (QL z)))
  have h10:Phi K u v x∈X.map (Phi K u v):=Submodule.mem_map_of_mem hx;obtain⟨c,hc⟩:=Submodule.mem_span_singleton.1 (h7 (PB hu hv h10));by_cases h9:c=0
  ·rw[←hc,h9,zero_smul]
  ·rw[←hc]at h10;exact absurd ((Submodule.smul_mem_iff _ h9).1 h10) hXz
 have hSr:Q8 e l l (Cor K e l l⊓radK K A):=KA H l l;have hrd:∀x∈τ,x∈rd τ→ Phi K u v x=0:=by
  intro x hx hxr;obtain⟨a,ha,b,hb,h1⟩:=X7 H hτ hx hxr;rw[h1,map_add,hzero _ (hSr.mul H hτ) n1 _ ha,hzero _ (hτ.mul H hSr) n2 _ hb,add_zero]
 refine le_antisymm ((hle τ hτ).trans ?_)
  ((Submodule.span_singleton_le_iff_mem _ _).2 (PB hu hv hτz))
 obtain⟨x0,hx0,hx0z⟩:=hτz;have hx0r:x0∉rd τ:=fun h7=>hz (by rw[←hx0z];exact hrd _ hx0 h7)
 rintro _ ⟨y,hy,rfl⟩;obtain⟨c,hc⟩:=hτ.J1 H hx0 hx0r hy;have h7:=hrd _ (sub_mem hy (QJ _ _ hx0)) hc;rw[map_sub,map_smul,sub_eq_zero,hx0z]at h7;rw[h7];exact QJ _ _ (QL z)
theorem WF (H:RH K e){j l i:Fin n}{U V:Submodule K A}{u v z:A}(hU:Q8 e j l U)
  (hV:Q8 e l i V)(hu:u∈U)(hu':u∉rd U)(hv:v∈V)(hv':v∉rd V)(hz:z≠0)
  (hζ:Q8 e j i (Q4 K {z}))(hl:∀x∈radK K A,x*(u*v)=0)
  (hr:∀x∈radK K A,u*v*x=0)(hzz:z∈U*radK K A*V) :
  ∃τ,Q8 e l l τ∧τ≤ radK K A∧U*radK K A*τ < U*τ∧U*τ*radK K A*V < U*τ*V ∧U*τ*V=Q4 K {z}:=by
 obtain⟨pU,pV⟩:=V4 H hU hV hu hu' hv hv' hl hr (fun h=>hz ((QI K).1 (h▸hzz)));have uu:=hU.ru H hu;have vv:=hV.lu H hv;have hSr:Q8 e l l (Cor K e l l⊓radK K A):=KA H l l;have hle:∀X,Q8 e l l X→ U*X*V≤ X.map (Phi K u v):=fun X hX =>
  UB (j:=j) (i:=i) uu vv pU pV hX fun x hx=>by rw[hX.1 x hx];exact hx
 have hz1:=UB (j:=j) (i:=i) uu vv pU pV hSr (fun x hx=>LQ H l hx) hzz;obtain⟨τ,hτ,hτJ,hτz,n1,n2⟩:=W4 H hz hz1;have hzτ:z∈U*τ*V:=PB hu hv hτz;refine⟨τ,hτ,hτJ,?_,?_,WE H hU hV hu hv hz hζ hle hτ hτz n1 n2⟩
 ·by_contra h7;have h8:=(K5 H ⟨_,_,hU⟩ ⟨_,_,hτ⟩ h7).trans (QAE H hU hτ);exact n1 (hle _ (hSr.mul H hτ) ((mul_le_mul' h8 le_rfl:U*τ*V≤ _) hzτ))
 ·by_contra h7;have h8:=K5 H ⟨_,_,hU.mul H hτ⟩ ⟨_,_,hV⟩ h7;have h9:=h8 hzτ;rw[QA U τ,QA U]at h9;have h10:U*(τ*radK K A*V)≤ U*(τ*(Cor K e l l⊓radK K A)*V):=mul_le_mul' le_rfl (QAF H hV hτ);refine n2 (hle _ (hτ.mul H hSr) ?_);rw[QA];exact h10 h9
theorem W5 (hz:Soc H ζ z){j i:Fin n}{W:Submodule K A}(hW:Q8 e j i W)(hzW:z∈W) :
  Q8 e j i (Q4 K {z}):=by
 obtain⟨j',i',hR'⟩:=ζ.2;have e2:j=j':=by
  by_contra hh;apply hz.z0;rw[←hW.lu H hzW,←hR'.lu H hz.mem,←QA,H.orth _ _ hh,zero_mul]
 have e3:i=i':=by
  by_contra hh;apply hz.z0;rw[←hR'.ru H hz.mem,←hW.ru H hzW,QA,H.orth _ _ hh,mul_zero]
 subst e2;subst e3;rw[←hz.sp];exact hR'
theorem UC (h:Lft H ζ z G)(hz:Soc H ζ z){ρ σ:Q_S H}
  (h3:ρ≠0)(h4:σ≠0)(h5:ρ*σ=0)(h6:G ρ*G σ≠0) :
  (∃τ,(YA H).N τ∧ρ*τ*σ=ζ)∧∃E,¬(YA H).N E∧ρ*E=ρ∧E*σ=σ:=by
 obtain⟨j,l,hR⟩:=ρ.2;obtain⟨l',i,hS⟩:=σ.2;obtain⟨m1,m2⟩:=h.mem ρ h3;obtain⟨m3,m4⟩:=h.mem σ h4;have hne:ρ.1*σ.1≠⊥:=fun h7=>h6 ((QI K).1 (h7▸QD m1 m3));obtain rfl:=JI H hR hS hne;refine⟨?_,⟨Cor K e l l,l,l,Q8.cor H l l⟩,fun h=>h l rfl,Subtype.ext (K6 H hR ((YF H).1 h3)),Subtype.ext (KS H hS ((YF H).1 h4))⟩;obtain⟨ε,hε⟩:=h.mul ρ σ;rw[h5,h.G0,zero_add]at hε;have hε0:ε≠0:=fun h7=>h6 (by rw[hε,h7,zero_smul])
 have h7:¬ρ.1*radK K A*σ.1 < ρ.1*σ.1:=fun h7=>hne (by rw[←JM h7,←KH,h5];rfl)
 have hzW:z∈ρ.1*σ.1:=by
  have h8:=QD m1 m3;rw[hε]at h8;exact(Submodule.smul_mem_iff _ hε0).1 h8
 obtain⟨τ,t1,t2,t3,t4,t5⟩:=WF H hR hS m1 m2 m3 m4 hz.z0 (W5 hz (hR.mul H hS) hzW)
  (fun x hx=>by rw[hε,QG,hz.l x hx,smul_zero])
  (fun x hx=>by rw[hε,QF,hz.r x hx,smul_zero]) (K5 H ρ.2 σ.2 h7 hzW)
 obtain⟨t,rfl⟩:∃t:Q_S H,t.1=τ:=⟨⟨τ,l,l,t1⟩,rfl⟩;refine⟨t,NL H t2,Subtype.ext ?_⟩;have s1:(ρ*t).1=ρ.1*t.1:=by rw[KH];exact JM t3
 rw[KH,s1,JM t4,t5,hz.sp]
theorem Lft.arr (h:Lft H ζ z G)(hz:Soc H ζ z)(hT0:T0 (YA H) (fun a=>a≠0∧a≠ζ)) :
  ∀ρ σ,(YA H).N ρ→ (YA H).N σ→ ρ≠0→ σ≠0→ ρ*σ=0 → ¬((YA H).Q9 ρ∧(YA H).Q9 σ)→ G ρ*G σ=0:=by
 intro ρ σ h1 h2 h3 h4 h5 h6;by_contra h7;refine h6 (hT0 ζ (fun ρ σ=>(YA H).N ρ∧(YA H).N σ∧ρ≠0∧σ≠0∧ρ*σ=0∧G ρ*G σ≠0)
  hz.ne (fun h8=>h8.2 rfl) ?_ ?_ ?_ ρ σ ⟨h1,h2,h3,h4,h5,h7⟩)
 ·rintro ρ σ ⟨h1,h2,h3,h4,h5,h7⟩;exact⟨h1,h2,h3,h4,h5,(UC h hz h3 h4 h5 h7).1⟩
 ·rintro a b σ ha hb hab ⟨h1,h2,h3,h4,h5,h7⟩;obtain⟨ε,hε⟩:=h.mul a b;obtain⟨ε',hε'⟩:=h.mul b σ;have h8:G (a*b)*G σ=G a*G (b*σ):=by
   have h9:G (a*b)=G a*G b - ε•z:=by rw[hε];abel
   rw[h9,sub_mul,QF,hz.r _ (h.J h2),smul_zero,sub_zero,QA,hε',mul_add,QG,hz.l _ (h.J ha),smul_zero,add_zero]
  rw[h8]at h7;have h9:b*σ≠0:=fun h9=>h7 (by rw[h9,h.G0,mul_zero])
  exact⟨h9,ha,(YA H).N_mul hb h2 h9,QB hab,h9,by rw[←QA];exact h5,h7⟩
 ·rintro ρ a b ha hb hab ⟨h1,h2,h3,h4,h5,h7⟩;obtain⟨ε,hε⟩:=h.mul a b;obtain⟨ε',hε'⟩:=h.mul ρ a;have h8:G ρ*G (a*b)=G (ρ*a)*G b:=by
   have h9:G (a*b)=G a*G b - ε•z:=by rw[hε];abel
   rw[h9,mul_sub,QG,hz.l _ (h.J h1),smul_zero,sub_zero,←QA,hε',add_mul,QF,hz.r _ (h.J hb),smul_zero,add_zero]
  rw[h8]at h7;have h9:ρ*a≠0:=fun h9=>h7 (by rw[h9,h.G0,zero_mul])
  exact⟨h9,(YA H).N_mul h1 ha h9,hb,h9,QC hab,by rw[QA];exact h5,h7⟩
theorem Lft.zeros (h:Lft H ζ z G)(hz:Soc H ζ z)(hT0:T0 (YA H) (fun a=>a≠0∧a≠ζ))
  (hT1:T1' (YA H) (fun a=>a≠0∧a≠ζ)):∃G',Lft H ζ z G' ∧∀ρ σ,(YA H).N ρ→ (YA H).N σ→ ρ≠0→ σ≠0→ ρ*σ=0→ G' ρ*G' σ=0:=by
 have:Finite (Q_S H):=Q_fin H
 let bad:(Q_S H→ A)→ Set (Q_S H × Q_S H):=fun G=>{p|(YA H).N p.1∧(YA H).N p.2∧p.1≠0 ∧p.2≠0∧p.1*p.2=0∧G p.1*G p.2≠0}
 suffices ∀m,∀G,Lft H ζ z G→ (bad G).ncard < m→ ∃G',Lft H ζ z G' ∧∀ρ σ,(YA H).N ρ→ (YA H).N σ→ ρ≠0→ σ≠0→ ρ*σ=0→ G' ρ*G' σ=0 from
  this _ G h (Nat.lt_succ_self _)
 intro m
 induction m with
 | zero=>intro G _ h1;exact absurd h1 (Nat.not_lt_zero _)
 | succ m ih =>
  intro G h hm;by_cases h1:∀ρ σ,(YA H).N ρ→ (YA H).N σ→ ρ≠0→ σ≠0→ ρ*σ=0→ G ρ*G σ=0
  ·exact⟨G,h,h1⟩
  push Not at h1;obtain⟨β,α,h2,h3,h4,h5,h6,h7⟩:=h1;have h8:=h.arr hz hT0;have h9:(YA H).Q9 β∧(YA H).Q9 α:=by by_contra h9;exact h7 (h8 β α h2 h3 h4 h5 h6 h9)
  obtain⟨⟨τ,hτ,h10⟩,h11⟩:=UC h hz h4 h5 h6 h7;obtain⟨T,θ,hs⟩:=hT1 ζ β α τ hz.ne (fun h=>h.2 rfl) h9.1 h9.2 hτ h11 h6 h10;obtain⟨G',h12,h13⟩:=h.kill hz h8 h4 h5 h6 h2 h3 hs;refine ih G' h12 (lt_of_lt_of_le (Set.ncard_lt_ncard ?_ (Set.toFinite _)) (Nat.lt_succ_iff.1 hm));refine⟨fun p hp=>?_,fun hsub=>?_⟩
  ·obtain⟨a1,a2,a3,a4,a5,a6⟩:=hp;exact⟨a1,a2,a3,a4,a5,(h13 _ _ a1 a2 a3 a4 a5 a6).1⟩
  ·obtain⟨a1,a2,a3,a4,a5,a6⟩:=hsub (show (β,α)∈bad G from ⟨h2,h3,h4,h5,h6,h7⟩);exact(h13 _ _ a1 a2 a3 a4 a5 a6).2 rfl
omit [FiniteDimensional K A] in
theorem TR [FiniteDimensional K A]{H:RH K e}{G:Q_S H→ A}(G0:G 0=0)(mem:∀ρ,ρ≠0→ G ρ∈ρ.1∧G ρ∉rd ρ.1)
  (idm:∀ρ i,ρ.1=Cor K e i i→ G ρ=e i)
  (mul:∀ρ σ,(YA H).N ρ→ (YA H).N σ→ ρ≠0→ σ≠0 → (ρ*σ≠0→ ∃c:K,c≠0∧G ρ*G σ=c•G (ρ*σ))∧(ρ*σ=0→ G ρ*G σ=0)) :
  ∃g:Submodule K A→ A,Gen e g∧JR H g:=by
 classical
 refine⟨fun W=>if h:JK e W then G ⟨W,h⟩ else 0,fun W hW h0=>?_,fun s t hs ht=>?_⟩
 ·change (dite _ _ _)∈W∧(dite _ _ _)∉rd W;rw[dif_pos hW];exact mem ⟨W,hW⟩ ((YF H).2 h0)
 ·have hg:∀s:Q_S H,(if h:JK e s.1 then G ⟨s.1,h⟩ else 0)=G s:=fun s=>dif_pos s.2
  simp only[hg];by_cases h1:(YA H).N s
  ·by_cases h2:(YA H).N t
   ·exact mul s t h1 h2 hs ht
   ·rw[U3 H G0 mem idm h2];exact⟨fun _=>⟨1,one_ne_zero,(one_smul _ _).symm⟩,fun h=>by rw[h,G0]⟩
  ·rw[U2 H G0 mem idm h1];exact⟨fun _=>⟨1,one_ne_zero,(one_smul _ _).symm⟩,fun h=>by rw[h,G0]⟩
theorem Lft.semi (h:Lft H ζ z G)(hz:Soc H ζ z)(hT0:T0 (YA H) (fun a=>a≠0∧a≠ζ))
  (hT1:T1' (YA H) (fun a=>a≠0∧a≠ζ))(hT2:T2 (YA H) (fun a=>a≠0∧a≠ζ))
  (hU:Uni (YA H) (fun a=>a≠0∧a≠ζ)):∃g:Submodule K A→ A,Gen e g∧JR H g:=by
 obtain⟨G₁,h1,h2⟩:=h.zeros hz hT0 hT1;obtain⟨G₂,h3,h4,h5⟩:=h1.contour hz h2 hT2 hU;refine TR h3.G0 h3.mem h3.idm fun ρ σ h6 h7 h8 h9=>⟨fun h10=>?_,h4 ρ σ h6 h7 h8 h9⟩;by_cases h11:ρ*σ=ζ
 ·obtain⟨κ,h12,h13⟩:=h3.coef hz h11;exact⟨κ,h12,by rw[h13,h11,h3.Gz]⟩
 ·exact⟨1,one_ne_zero,by rw[one_smul];exact h5 ρ σ h6 h7 h10 h11⟩
theorem rescale {A:Type} [Ring A][Algebra K A][FiniteDimensional K A]{e:Fin n→ A}(H:RH K e){g:Submodule K A→ A}(hg:Gen e g)
  (hs:JR H g):∃G:Q_S H→ A,G 0=0∧(∀ρ,ρ≠0→ G ρ∈ρ.1∧G ρ∉rd ρ.1) ∧(∀ρ i,ρ.1=Cor K e i i→ G ρ=e i)∧∀ρ σ,G ρ*G σ=G (ρ*σ):=by
 classical
 let R:=YA H;have hc0:∀s t:Q_S H,∃c:Kˣ,s*t≠0→ g s.1*g t.1=(c:K)•g (s*t).1:=by
  intro s t;by_cases h:s*t≠0
  ·obtain⟨c,h1,h2⟩:=(hs s t (QB h) (QC h)).1 h;exact⟨Units.mk0 c h1,fun _=>h2⟩
  ·exact⟨1,fun h'=>absurd h' h⟩
 choose c hc using hc0;have hg0:∀s:Q_S H,s≠0→ g s.1≠0:=fun s h h1 =>
  (hg s.1 s.2 ((YF H).1 h)).2 (h1▸zero_mem _)
 have hco:∀a b d:Q_S H,a*b*d≠0→ c a b*c (a*b) d=c b d*c a (b*d):=by
  intro a b d h;have h':a*(b*d)≠0:=by rwa [←QA]
  have h1:(g a.1*g b.1)*g d.1=((c a b:K)*c (a*b) d)•g (a*b*d).1:=by rw[hc a b (QB h),QF,hc _ _ h,smul_smul]
  have h2:g a.1*(g b.1*g d.1)=((c b d:K)*c a (b*d))•g (a*b*d).1:=by rw[hc b d (QC h'),QG,hc _ _ h',smul_smul,QA a]
  rw[QA,h2]at h1;exact Units.ext (smul_left_injective K (hg0 _ h) h1).symm
 obtain⟨d,D,hD,hd⟩:=PE H;obtain⟨L,hL⟩:=PD H hg hs;obtain⟨f,hf⟩:=Ray.trivialize (R:=R) (c:=c) (d:=d) (V:=fun s=>s≠0) hD hd
  (fun s t h1 _=>⟨QB h1,QC h1⟩)
  (fun s t u _ _ _ h1=>hco s t u h1)
  ⟨L,fun m ρ hT=>hL m ρ (fun i h1 h2=>(hT.2.1 i h1 h2).1)
   (fun i h1 h2=>hT.2.2.1 i h1 h2)⟩
  (by
   rintro⟨ρ,hρ⟩;have h1:=hL (L+1) ρ (fun i h1 _=>(hρ i h1).1) (fun i h1 _=>(hρ i h1).2.2);omega)
 let F:Q_S H→ Kˣ:=fun s=>if R.N s then f s else c s s
 have hF:∀s t:Q_S H,s*t≠0→ c s t*F (s*t)=F s*F t:=by
  intro s t h;by_cases h1:R.N s
  ·by_cases h2:R.N t
   ·have h3:=hf s t h1 h2 h h;rw[show F s=f s from if_pos h1,show F t=f t from if_pos h2,show F (s*t)=f (s*t)from if_pos (R.N_mul h1 h2 h)];unfold Ray.Df at h3;rw[mul_right_comm,mul_right_comm _ (f s)⁻¹,mul_inv_eq_one,mul_inv_eq_iff_eq_mul]at h3;rw[h3,mul_comm]
   ·have h3:=R.mul_id h2 h;have h4:t*t=t:=R.mul_id h2 (QC (a:=s) (by rw[←QA,h3];exact h))
    have h5:=hco s t t (by rw[h3];exact h)
    rw[h3,h4,mul_right_cancel_iff]at h5;rw[h3,h5,show F t=c t t from if_neg h2,mul_comm]
  ·have h3:=R.id_mul h1 h;have h4:s*s=s:=R.id_mul h1 (QB (b:=t) (by rw[QA,h3];exact h))
   have h5:=hco s s t (by rw[h4];exact h)
   rw[h3,h4,mul_left_inj]at h5;rw[h3,←h5,show F s=c s s from if_neg h1]
 let G:Q_S H→ A:=fun s=>if s=0 then 0 else ((F s)⁻¹:Kˣ)•g s.1
 have G0:G 0=0:=if_pos rfl;have G1:∀s,s≠0→ G s=((F s)⁻¹:Kˣ)•g s.1:=fun s h=>if_neg h;have mem:∀ρ,ρ≠0→ G ρ∈ρ.1∧G ρ∉rd ρ.1:=by
  intro ρ hρ;have h1:=hg ρ.1 ρ.2 ((YF H).1 hρ);rw[G1 ρ hρ,Units.smul_def];exact⟨QJ _ _ h1.1,fun h2=>h1.2 ((Submodule.smul_mem_iff _ (Units.ne_zero _)).1 h2)⟩
 have mul:∀ρ σ,G ρ*G σ=G (ρ*σ):=by
  intro s t;by_cases h1:s=0
  ·rw[h1,zero_mul,G0,zero_mul]
  by_cases h2:t=0
  ·rw[h2,mul_zero,G0,mul_zero]
  by_cases h:s*t=0
  ·rw[h,G0,G1 s h1,G1 t h2,smul_mul_smul_comm,(hs s t h1 h2).2 h,smul_zero]
  ·rw[G1 s h1,G1 t h2,G1 _ h,smul_mul_smul_comm,hc _ _ h,←Units.smul_def,smul_smul];congr 1;have h3:=hF s t h;rw[←mul_inv,inv_mul_eq_iff_eq_mul,eq_mul_inv_iff_mul_eq,h3]
 refine⟨G,G0,mem,fun ρ i hi=>?_,mul⟩;have hN:¬(YA H).N ρ:=fun h=>h i hi;have h0:ρ≠0:=(YF H).2 (by
  rw[hi];exact fun h=>H.ne i ((QI K).1 (h▸(show e i*e i*e i=e i by rw[H.id,H.id]))))
 have h1:G ρ∈Cor K e i i:=hi▸(mem ρ h0).1;have h2:e i*G ρ=G ρ:=(Q8.cor H i i).lu H h1;have h3:G ρ*e i=G ρ:=(Q8.cor H i i).ru H h1;have hρρ:ρ*ρ=ρ:=Subtype.ext (by
  rw[KH];conv_lhs=>arg 1;rw[hi]
  exact KS H (hi▸Q8.cor H i i) ((YF H).1 h0))
 have h4:G ρ*G ρ=G ρ:=by rw[mul,hρρ]
 have h5:G ρ≠0:=fun h=>(mem ρ h0).2 (h▸zero_mem _);obtain⟨c,hc'⟩:=H.loc i (G ρ);rw[h2,h3]at hc';have h6:G ρ*(G ρ - c•e i)∈QZ A:=Ideal.mul_mem_left _ _ hc';rw[mul_sub,h4,QG,h3]at h6;by_cases h7:c=1
 ·rw[h7,one_smul]at hc';have h8:e i - G ρ=0:=J7 (by rw[mul_sub,sub_mul,sub_mul,H.id,h2,h3,h4];abel)
   (by rw[←neg_sub];exact neg_mem hc')
  exact(sub_eq_zero.1 h8).symm
 ·exfalso;apply h5;refine J7 h4 ?_;have h8:(1 - c)•G ρ∈QZ A:=by rw[sub_smul,one_smul];exact h6
  exact((radK K A).smul_mem_iff (sub_ne_zero.2 (Ne.symm h7))).1 h8
theorem V5 {B:Type} [Ring B][Algebra K B][FiniteDimensional K B]{π:A →ₐ[K] B}(M:QM H ζ π)
  (H':RH K (fun i=>π (e i))){g:Submodule K B→ B}(hg:Gen (fun i=>π (e i)) g)(hs:JR H' g) :
  ∃z G,Soc H ζ z∧Lft H ζ z G:=by
 classical
 obtain⟨G',G0,mem,idm,mul⟩:=rescale H' hg hs;obtain⟨z,hz1,hz2⟩:=JU ((YF H).1 M.z0);have hz0:z≠0:=fun h=>hz2 (h▸zero_mem _);have hl:∀x∈radK K A,x*z=0:=fun x hx =>
  (QI K).1 (M.z1▸QD hx hz1)
 have hr:∀x∈radK K A,z*x=0:=fun x hx =>
  (QI K).1 (M.z2▸QD hz1 hx)
 have hsp:ζ.1=Q4 K {z}:=by
  refine le_antisymm (fun w hw=>?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hz1);obtain⟨j,i,hR⟩:=ζ.2;obtain⟨c,hc⟩:=hR.J1 H hz1 hz2 hw;have h1:rd ζ.1=⊥:=by unfold rd;rw[M.z1,M.z2,bot_sup_eq]
  rw[h1,QI,sub_eq_zero]at hc;rw[hc];exact QJ _ _ (QL z)
 have hz:Soc H ζ z:=⟨hz0,hsp,hl,hr⟩;have hτ:∀ρ σ,M.τ H' (ρ*σ)=M.τ H' ρ*M.τ H' σ:=(M.thom H').mul;have hτ0:M.τ H' 0=0:=Subtype.ext (Submodule.map_bot _);have hτζ:M.τ H' ζ=0:=Subtype.ext (by
  change ζ.1.map π.toLinearMap=⊥;rw[eq_bot_iff,Submodule.map_le_iff_le_comap];exact fun w hw=>(QI K).2 ((M.ker w).2 hw))
 have hτn:∀ρ,ρ≠0→ ρ≠ζ→ M.τ H' ρ≠0:=fun ρ h1 h2=>(YF H').2 (M.N6 h1 h2);have hex:∀ρ:Q_S H,∃a,(ρ=0→ a=0)∧(ρ=ζ→ a=z)∧(ρ≠0→ a∈ρ.1∧a∉rd ρ.1) ∧(∀i,ρ.1=Cor K e i i→ a=e i)∧π a=G' (M.τ H' ρ):=by
  intro ρ;have hid:∀i,e i∈Cor K e i i:=fun i=>show e i*e i*e i=e i by rw[H.id,H.id]
  by_cases h1:ρ=0
  ·refine⟨0,fun _=>rfl,fun h=>absurd (h.symm.trans h1) M.z0,fun h=>absurd h1 h,fun i hi=>?_,?_⟩
   ·rw[h1]at hi;have h2:(⊥:Submodule K A)=Cor K e i i:=hi;exact absurd ((QI K).1 (show e i∈(⊥:Submodule K A) by rw[h2];exact hid i)) (H.ne i)
   ·rw[map_zero,h1,hτ0,G0]
  by_cases h2:ρ=ζ
  ·refine⟨z,fun h=>absurd h h1,fun _=>rfl,fun _=>h2▸⟨hz1,hz2⟩,fun i hi=>?_,?_⟩
   ·exact absurd (J7 (H.id i) (M.zJ (h2▸hi▸hid i))) (H.ne i)
   ·rw[h2,hτζ,G0];exact(M.ker z).2 hz1
  by_cases h3:∃i,ρ.1=Cor K e i i
  ·obtain⟨i,hi⟩:=h3;have h4:∀k,ρ.1=Cor K e k k→ e i=e k:=fun k hk=>by
    obtain⟨rfl,-⟩:=Q8.uniq H (hi▸Q8.cor H i i:Q8 e i i ρ.1) (hk▸Q8.cor H k k) ((YF H).1 h1);rfl
   refine⟨e i,fun h=>absurd h h1,fun h=>absurd h h2,fun _=>⟨hi▸hid i,fun h=>?_⟩,h4,?_⟩
   ·have h5:rd ρ.1≤ radK K A:=sup_le (Submodule.mul_le.2 fun x hx y _=>JA hx)
     (Submodule.mul_le.2 fun x _ y hy=>JJ hy)
    exact H.ne i (J7 (H.id i) (h5 h))
   ·refine(idm (M.τ H' ρ) i ?_).symm;change ρ.1.map π.toLinearMap=_;rw[hi];ext b;constructor
    ·rintro⟨a,ha,rfl⟩;have ha':e i*a*e i=a:=ha;change π (e i)*π a*π (e i)=π a;rw[←map_mul,←map_mul,ha']
    ·intro hb;obtain⟨a,rfl⟩:=M.surj b;have hb':π (e i)*π a*π (e i)=π a:=hb;refine⟨e i*a*e i,?_,?_⟩
     ·change e i*(e i*a*e i)*e i=e i*a*e i;rw[QA (e i) a,←QA (e i) (e i),H.id,QA,QA a,H.id]
     ·change π (e i*a*e i)=_;rw[map_mul,map_mul];exact hb'
  ·have h4:=mem _ (hτn ρ h1 h2);obtain⟨a,ha,ha'⟩:=h4.1;have ha2:π a=G' (M.τ H' ρ):=ha';refine⟨a,fun h=>absurd h h1,fun h=>absurd h h2,fun _=>⟨ha,fun h=>h4.2 ?_⟩,fun i hi=>absurd ⟨i,hi⟩ h3,ha2⟩;have h5:(rd ρ.1).map π.toLinearMap≤ rd (M.τ H' ρ).1:=by
    change (radK K A*ρ.1⊔ρ.1*radK K A).map π.toLinearMap ≤
     radK K B*ρ.1.map π.toLinearMap⊔ρ.1.map π.toLinearMap*radK K B
    rw[Submodule.map_sup,←M.PO];exact sup_le_sup (Submodule.map_mul _ _ π).le (Submodule.map_mul _ _ π).le
   rw[←ha2];exact h5 ⟨a,h,rfl⟩
 choose G h1 h2 h3 h4 h5 using hex;refine⟨z,G,hz,h1 0 rfl,h2 ζ rfl,h3,h4,fun ρ σ=>?_⟩;have h6:G ρ*G σ - G (ρ*σ)∈ζ.1:=by rw[←M.ker,map_sub,map_mul,h5,h5,h5,hτ,mul,sub_self]
 rw[hsp]at h6;obtain⟨ε,hε⟩:=Submodule.mem_span_singleton.1 h6;exact⟨ε,by rw[hε];abel⟩
end Lift2
section NoLoop
variable {K A:Type} [Field K][Ring A][Algebra K A][FiniteDimensional K A]{n:ℕ}{e:Fin n→ A}
theorem W6 (H:RH K e){d:ℕ}(hd:GlDimLE A d) :
  ∀i,∀x∈QZ A,e i*x*e i∈radK K A*radK K A:=by
 intro i x hx;by_contra hw;have hw1:e i*x*e i∉radK K A*radK K A⊔Q4 K {e i}:=by
  intro h1;obtain⟨s,hs,t,ht,h2⟩:=Submodule.mem_sup.1 h1;obtain⟨c,rfl⟩:=Submodule.mem_span_singleton.1 ht;have hsJ:s∈radK K A:=(Submodule.mul_le.2 fun x hx y _=>JA hx:radK K A*radK K A≤ radK K A) hs;have h3:c•e i∈radK K A:=by
   have h4:c•e i=e i*x*e i - s:=by rw[←h2];abel
   rw[h4];exact sub_mem (JA (JJ hx)) hsJ
  have h5:c=0:=by
   by_contra h5;exact H.ne i (J7 (H.id i) ((Submodule.smul_mem_iff _ h5).1 h3))
  rw[h5,zero_smul,add_zero]at h2;exact hw (h2▸hs)
 obtain⟨ψ,h1,h2⟩:=Submodule.exists_le_ker_of_notMem hw1;have hJJ:∀a∈radK K A,∀b∈radK K A,ψ (a*b)=0:=fun a ha b hb =>
  LinearMap.mem_ker.1 (h2 (QH (QD ha hb)))
 have he:ψ (e i)=0:=LinearMap.mem_ker.1 (h2 (QK (QL _)));let φ:A →ₗ[K] K:=ψ.comp ((Q6 K (e i)).comp (Q7 K (e i)));have hφ:∀a,φ a=ψ (e i*a*e i):=fun a=>by
  change ψ (e i*(a*e i))=_;rw[QA]
 have h1i:(1:A) - e i=∑ k∈Finset.univ.erase i,e k:=by rw[←H.sum,←Finset.add_sum_erase _ _ (QV i)];abel
 have hoff1:∀a,e i*a*(1 - e i)∈radK K A:=fun a=>by
  rw[h1i,Finset.mul_sum];exact sum_mem fun k hk=>H.off k i (Finset.ne_of_mem_erase hk) a
 have hoff2:∀a,(1 - e i)*(a*e i)∈radK K A:=fun a=>by
  rw[h1i,Finset.sum_mul];refine sum_mem fun k hk=>?_;rw[←QA];exact H.off i k (Finset.ne_of_mem_erase hk).symm a
 choose c hc using fun a=>H.loc i a;have hform:∀a b,φ (a*b)=c a*φ b+c b*φ a:=by
  intro a b;have h3:e i*(a*b)*e i=c a•(e i*b*e i)+c b•(e i*a*e i) - (c a*c b)•e i +
    (e i*a*e i - c a•e i)*(e i*b*e i - c b•e i) +
    (e i*a*(1 - e i))*((1 - e i)*(b*e i)):=by
   have h4:(1 - e i)*(1 - e i)=1 - e i:=by simp only[mul_sub,sub_mul,mul_one,one_mul,H.id];abel
   have h5:(e i*a*(1 - e i))*((1 - e i)*(b*e i))=e i*a*b*e i - e i*a*e i*b*e i:=by
    rw[QA (e i*a),←QA (1 - e i) (1 - e i),h4];simp only[sub_mul,mul_sub,one_mul,QA]
   have h6:(e i*a*e i)*(e i*b*e i)=e i*a*e i*b*e i:=by
    rw[QA (e i) b,←QA (e i*a*e i),QA (e i*a) (e i) (e i),H.id];simp only[QA]
   have h7:e i*a*e i*e i=e i*a*e i:=by rw[QA (e i*a),H.id]
   have h8:e i*(e i*b*e i)=e i*b*e i:=by rw[QA (e i) b,←QA (e i) (e i),H.id]
   rw[h5,sub_mul,mul_sub,mul_sub,h6,QG,QF,smul_mul_smul_comm,h7,h8,H.id,←QA (e i) a b]
   module
  rw[hφ,hφ,hφ,h3,map_add,map_add,map_sub,map_add,map_smul,map_smul,map_smul,he,hJJ _ (hc a) _ (hc b),hJJ _ (hoff1 a) _ (hoff2 b)];simp only[smul_eq_mul,mul_zero,sub_zero,add_zero]
 have h3:=PT hd φ (fun a b=>by rw[hform,hform,add_comm]) hx
 exact h1 ((hφ x).symm.trans h3)
end NoLoop
section Induct
open Ray
structure U4:Prop where
 NQ:∀{K A:Type} [Field K] [Infinite K] [Ring A] [Algebra K A] [FiniteDimensional K A] {n:ℕ}
  {e:Fin n→ A}(H:RH K e)(g:Submodule K A→ A),Gen e g→ JR H g → Ray.Ex (YA H) (fun a=>a≠0)∧Ray.Ex (YA H).op (fun a=>a.unop≠0)
 t0:∀{S:Type} [SemigroupWithZero S] (R:Ray S) (V:S→ Prop),Good R V→ T0 R V
 t1:∀{S:Type} [SemigroupWithZero S] (R:Ray S) (V:S→ Prop),Good R V→ T1' R V
 t2:∀{S:Type} [SemigroupWithZero S] (R:Ray S) (V:S→ Prop),Good R V→ T2 R V
 uni:∀{S:Type} [SemigroupWithZero S] (R:Ray S) (V:S→ Prop),Good R V→ Uni R V
theorem WG (C:U4){K:Type} [Field K][Infinite K]{n:ℕ}:∀(m:ℕ)(A:Type) [Ring A]
  [Algebra K A][FiniteDimensional K A](e:Fin n→ A)(H:RH K e),(∀i,∀x∈QZ A,e i*x*e i∈radK K A*radK K A)→ Q0 K A < m → ∃g:Submodule K A→ A,Gen e g∧JR H g:=by
 intro m
 induction m with
 | zero=>intro A _ _ _ e H _ h;exact absurd h (Nat.not_lt_zero _)
 | succ m ih =>
  intro A _ _ _ e H hnl hm;by_cases hJ:∃x∈QZ A,x≠0
  ·obtain⟨ζ,B,_,_,π,M⟩:=VM H hJ
   have:FiniteDimensional K B:=M.fin
   obtain⟨g,hg,hs⟩:=ih B _ M.rh (M.hnl hnl) (lt_of_lt_of_le M.finrank_lt (Nat.lt_succ_iff.1 hm));obtain⟨E,E'⟩:=C.NQ M.rh g hg hs;have hG:=M.VF M.rh hnl E E';obtain⟨z,G,hz,h⟩:=V5 M M.rh hg hs;exact h.semi hz (C.t0 _ _ hG) (C.t1 _ _ hG) (C.t2 _ _ hG) (C.uni _ _ hG)
  ·push Not at hJ;have hN:∀ρ:Q_S H,ρ≠0→ ∃i,ρ.1=Cor K e i i:=by
    intro ρ hρ;obtain⟨j,i,hR⟩:=ρ.2;rcases hR.cases H with h1|h1
    ·exact absurd (Subtype.ext (eq_bot_iff.2 fun w hw=>(QI K).2 (hJ w (h1 hw)))) hρ
    ·exact⟨i,h1.2⟩
   classical
   let G:Q_S H→ A:=fun ρ=>if h:∃i,ρ.1=Cor K e i i then e h.choose else 0
   have hid:∀i,e i∈Cor K e i i:=fun i=>show e i*e i*e i=e i by rw[H.id,H.id]
   have hc0:∀i,Cor K e i i≠⊥:=fun i h=>H.ne i ((QI K).1 (h▸hid i));have idm:∀ρ i,ρ.1=Cor K e i i→ G ρ=e i:=by
    intro ρ i hi;have h:∃i,ρ.1=Cor K e i i:=⟨i,hi⟩;obtain⟨k,hk,h1⟩:∃k,ρ.1=Cor K e k k∧G ρ=e k:=⟨_,h.choose_spec,dif_pos h⟩;have h2:=Q8.uniq H (by rw[hi];exact Q8.cor H i i:Q8 e i i ρ.1)
     (by rw[hk];exact Q8.cor H k k:Q8 e k k ρ.1) (by rw[hi];exact hc0 i)
    rw[h1,←h2.1]
   refine TR (G:=G) (dif_neg ?_) ?_ idm ?_
   ·rintro⟨i,hi⟩;exact hc0 i hi.symm
   ·intro ρ hρ;obtain⟨i,hi⟩:=hN ρ hρ;rw[idm ρ i hi];refine⟨by rw[hi];exact hid i,fun h=>H.ne i (hJ _ ?_)⟩
    exact(sup_le (Submodule.mul_le.2 fun x hx y _=>JA hx)
     (Submodule.mul_le.2 fun x _ y hy=>JJ hy):rd ρ.1≤ radK K A) h
   ·intro ρ σ h1 _ h3 _;obtain⟨i,hi⟩:=hN ρ h3;exact absurd hi (h1 i)
theorem VH (C:U4):type_of% @OMA.S_mo_348340.main:=by
 refine VB fun K _ _ n a _ A _ _ _ hQ hrep ⟨d,hd⟩=>?_;obtain⟨e,hid,horth,hsum,hs,ho,-⟩:=hQ;rcases isEmpty_or_nonempty (Fin n)with hn|hn
 ·have h1:(1:A)=0:=by rw[←hsum];exact Finset.sum_of_isEmpty _
  have:Subsingleton A:=subsingleton_of_zero_eq_one h1.symm
  exact⟨0,Fin.elim0,linearIndependent_empty_type,Subsingleton.elim _ _,fun i=>i.elim0⟩
 have H:RH K e:=⟨hrep,hn,fun i=>(hid i).2,fun i=>(hid i).1,horth,hsum,hs,ho⟩;obtain⟨g,hg,hs⟩:=WG C _ A e H (W6 H hd) (Nat.lt_succ_self _);exact XI H hg hs
end Induct
theorem VQ (hex:∀{K A:Type} [Field K][Infinite K][Ring A][Algebra K A][FiniteDimensional K A]{n:ℕ}
  {e:Fin n→ A}(H:RH K e)(g:Submodule K A→ A),Gen e g→ JR H g → Ray.Ex (YA H) (fun a=>a≠0)∧Ray.Ex (YA H).op (fun a=>a.unop≠0)) :
  type_of% @OMA.S_mo_348340.main :=VH ⟨hex,fun _ _ G=>Ray.ZE G,fun _ _ G=>Ray.ZM G G.LA G.NB,fun _ _ G=>Ray.ZJ G G.LA G.NB,fun _ _ G=>G.uni⟩
theorem main_final:type_of% @OMA.S_mo_348340.main :=VQ fun H _ hg hs=>NQ H hg hs (UT H hg hs).1 (UT H hg hs).2
end Burn
theorem OMA.solution:type_of% @OMA.S_mo_348340.main:=Burn.main_final
