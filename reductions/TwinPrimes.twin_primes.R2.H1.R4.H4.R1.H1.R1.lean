import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1
import Mathlib

open Real renaming eulerMascheroniConstant → γ
open Finset renaming Icc → I, Ioc → J
open Real renaming log → ℓ
open Real renaming exp → ξ
open ArithmeticFunction renaming vonMangoldt → ψ
open _root_.Nat renaming Prime → P
open _root_.Nat renaming Coprime → O
open _root_.Nat renaming primeFactors → pf
open _root_.Nat renaming totient → φ
open _root_.Nat renaming divisors → dv
open Filter Finset Real
open ArithmeticFunction (vonMangoldt)
open scoped Classical Topology BigOperators Interval

namespace TailPrimeProduct
open Filter Finset Real
open scoped Classical Topology Interval BigOperators
theorem same_primes (n : ℕ) :
    (Ioc 0 n).filter Nat.Prime = (range (n+1)).filter Nat.Prime := by
  ext p
  simp only [mem_filter,mem_Ioc,mem_range]
  constructor
  · rintro ⟨⟨_,hp⟩,hprime⟩
    exact ⟨Nat.lt_succ_of_le hp,hprime⟩
  · rintro ⟨hp,hprime⟩
    exact ⟨⟨hprime.pos,Nat.le_of_lt_succ hp⟩,hprime⟩
private theorem product_limit (h :
  ∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→
    let P:=(Ioc 0 n).filter Nat.Prime
    |(∑ p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
    ∃ E:ℝ,|E|≤K/log n∧(∏ p∈P,(1-(1:ℝ)/p))=exp (-eulerMascheroniConstant)*exp E/log n) :
    Tendsto (fun n : ℕ => (∏ p ∈ (range (n+1)).filter Nat.Prime, (1-(1:ℝ)/p))*log n)
      atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  obtain ⟨_,C,_,hb⟩ := h
  have hex (n : ℕ) : ∃ v : ℝ, 2 ≤ n → |v| ≤ C/log n ∧
      (∏ p ∈ (range (n+1)).filter Nat.Prime, (1-(1:ℝ)/p)) =
        exp (-eulerMascheroniConstant)*exp v/log n := by
    by_cases hn : 2 ≤ n
    · obtain ⟨v,hv,he⟩ := (hb n hn).2
      rw [same_primes n] at he
      exact ⟨v,fun _ => ⟨hv,he⟩⟩
    · exact ⟨0,fun h' => (hn h').elim⟩
  choose v hv using hex
  have hl : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto v atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hl :
      Tendsto (fun n : ℕ => C/log (n:ℝ)) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    rw [Real.norm_eq_abs]
    exact (hv n hn).1
  have hlim : Tendsto (fun n : ℕ => exp (-eulerMascheroniConstant)*exp (v n))
      atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
    simpa only [Function.comp_apply, Real.exp_zero, mul_one] using
      (((Real.continuous_exp.tendsto 0).comp hzero).const_mul (exp (-eulerMascheroniConstant)))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hm : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [(hv n hn).2,div_mul_cancel₀ _ hm.ne']

end TailPrimeProduct

private theorem band_redundant {x:ℝ} {q:ℕ} {p:Prop} :
    (x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧2*x<(q:ℝ)^3∧(q:ℝ)^5≤x^2∧p) ↔
    (2*x<(q:ℝ)^3∧(q:ℝ)^5≤x^2∧p) := by
  constructor
  · exact fun h => h.2.2
  · intro h
    have h₁ : x<(q:ℝ)^3 := by
      by_cases hx : 0≤x
      · linarith [h.1]
      · exact (lt_of_not_ge hx).trans_le (by positivity)
    have h₂ : (q:ℝ)^5≤(2*x)^2 := h.2.1.trans (by nlinarith [sq_nonneg x])
    exact ⟨h₁,h₂,h⟩

open scoped Classical
open InversePhase renaming rowCost → ρ, taylorCost → σ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1

def H1 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)+Nat.find (σ e b)≤N)→
  (Tendsto (fun n:ℕ=>(∏ p∈(range (n+1)).filter Nat.Prime,(1-(1:ℝ)/p))*log n) atTop (𝓝 (exp (-Real.eulerMascheroniConstant))))→(∃ a>(0:ℝ),∀ A>(0:ℝ),∃ C>(0:ℝ),∀ {d:ℕ} [NeZero d] (χ:DirichletCharacter ℂ d),χ≠1→∀ {y:ℕ},2≤y→(d:ℝ)≤(log y)^A→‖∑ n∈Icc 1 y,(vonMangoldt n:ℂ)*χ (n:ZMod d)‖≤C*((y:ℝ)*exp (-(a*sqrt (log y))))) →
  let c:ℝ:=1/2000000000
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→
  ∀ η ε:ℝ,0<η→0<ε→∀ᶠ x:ℝ in atTop,
  let l:=(2-4*a)/3-1/1000000
  let V(f:ArithmeticFunction ℝ)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q
  ∀ w:ArithmeticFunction ℝ,V w (x^l)→(∃ Q:Finset ℕ,2∉Q∧∀ n,w n≠0→n.primeFactors⊆Q)→
  (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^l→∃ f g,V f Q∧V g R∧w=f*g)→
  (∀ u:ℝ,0≤u→u≤l→∃ f g,V f (x^(u+c))∧V g (x^(l-u))∧
  (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→
  let I:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter P
  let Q:=(Icc 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>
    let r:ℝ:=q
    P q∧x<r^3∧r^5≤(2*x)^2∧2*x<r^3∧r^5≤x^2∧a<log r/log x∧log r/log x≤b
  |∑ q∈Q,∑ n∈Icc 1 ⌊x^l⌋₊,w n*((∑ p∈I,if (p+2)%(q*n)=0 then (1:ℝ) else 0)-I.card/(φ (q*n):ℝ))|≤ε*(x/(log x)^2)

def H2 : Prop :=
 (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  let A(b:Bool):ℝ:=if b then 0 else 2*ξ γ
 let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
 let Z:=∏' p:ℕ,if P p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1
 (∃M K:ℝ,0<K∧∀n:ℕ,2≤n→let P:=(J 0 n).filter P
 |(∑p∈P,(1:ℝ)/p)-(ℓ (ℓ n)+M)|≤K/ℓ n∧∃E:ℝ,|E|≤K/ℓ n∧(∏p∈P,(1-(1:ℝ)/p))=ξ (-γ)*ξ E/ℓ n)→1/2≤Z→(let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
 (∀b s,1≤ s→0≤G b s)∧∃C>0,∀S:BoundingSieve,let W:=pf S.prodPrimes;∀K:ℝ,2≤K→(∀x y:ℝ,2≤x→x≤y→(∏p∈W.filter (fun p:ℕ=>x≤↑p∧↑p<y),(1-S.nu p)⁻¹)≤ℓ y/ℓ x*(1+K/ℓ x))→∀D z:ℝ,1<D→1<z→z≤D→(∀p∈W,↑p<z)→let t:=ℓ (⌈D⌉₊:ℝ);let s:=t/ℓ z
 2≤ s→s^13≤t→ξ 1≤t→∀b:Bool,let V:=∏p∈W,(1-S.nu p);let E:=ξ (sqrt K)*t^(-(1/3:ℝ))
 |(∑u∈W.powerset,(if ↑(u.prod id)<D∧(∀p∈u,let v:=u.filter (p≤·);v.card%2=(if b then 1 else 0)→↑(v.prod id)*(p:ℝ)^2<D)
 then (-1:ℝ)^u.card else 0)*∏p∈u,S.nu p)-V|≤V*min (G b s+C*ξ (-s)*E) (C*ξ (-s)*(1+E)))→(∀t<(1/2:ℝ),∀A≥(1:ℝ),∃C>(0:ℝ),∀{x:ℝ},3≤x→(∑q∈I 1 ⌊x^t⌋₊,⨆a:(ZMod q)ˣ,⨆y:Fin (⌊x⌋₊+1),|(∑n∈I 1 y.val,if (a:ZMod q)=n then ψ n else 0)-(∑n∈I 1 y.val,ψ n)/↑(φ q)|)≤C*(x/(ℓ x)^A))→∀a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→let Y:=List (ℝ×ℝ);let L(T:Y):=(2-4*a)/3-1/1000000-(T.map Prod.snd).sum
 let B(z:ℝ):=(range (⌊z⌋₊+1)).filter (fun p:ℕ=>P p∧2<p∧↑p<z)
 let F(x:ℝ)(T:Y)(h:ℕ→ℝ):=∑q∈(I 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>
  P q∧2*x<↑q^3∧↑q^5≤x^2∧a<ℓ q/ℓ x∧ℓ q/ℓ x≤b),T.foldr (fun p g n=>∑r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
 let C (x z:ℝ) T:=F x T (fun n=>∑p∈(J ⌊x⌋₊ ⌊2*x⌋₊).filter P with n∣p+2,if O ((p+2)/n) ((B z).prod id) then (1:ℝ) else 0)
 let E x T:=4*Z*(x/(ℓ x)^2)/L T*F x T (fun q=>1/↑q)
 (∀T,T.length≤160→1/(8*2^T.length)≤L T→(∀p∈T,1/2^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/2^200)→(∀S p R,T=S++(p::R)→2*p.2≤L S)→∀(j:Bool) t,(if j then 2 else 1)≤t→t≤7→∀e>0,∀ᶠ x:ℝ in atTop,let r:=if j then (-1:ℝ) else 1;r*C x (x^(L T/t)) T≤(r*(t*(ξ (-γ)*(U ⌈t⌉₊ j t/t))/2)+e)*E x T)→∀ᶠ x:ℝ in atTop,C x (x^(L []/(9/4))) []≤97519/100000*E x []

def H3 : Prop :=
  let A(b:Bool):ℝ:=if b then 0 else 2*exp γ;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
 let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>P p∧2<p∧↑p<z
 (∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→
 let P:=(Ioc 0 n).filter Nat.Prime
 |(∑ p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
 ∃ E:ℝ,|E|≤K/log n∧(∏ p∈P,(1-(1:ℝ)/p))=exp (-γ)*exp E/log n)→(Tendsto (fun x:ℝ=>(Nat.primeCounting ⌊x⌋₊:ℝ)*log x/x) atTop (𝓝 1))→(let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
 (∀ b s,1≤ s→0≤G b s)∧∃ C>0,∀ S:BoundingSieve,let W:=pf S.prodPrimes
 ∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→(∏ p∈W.filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈W,(p:ℝ)<z)→let t:=log (⌈D⌉₊:ℝ);let s:=t/log z
 2≤ s→s^13≤t→exp 1≤t→∀ b:Bool,let V:=∏ p∈W,(1-S.nu p);let E:=exp (sqrt K)*t^(-(1/3:ℝ))
 |(∑ u∈W.powerset,(if ↑(u.prod id)<D∧(∀ p∈u,let v:=u.filter (p≤·);
 v.card%2=(if b then 1 else 0)→↑(v.prod id)*(p:ℝ)^2<D)
 then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E)))→let V (f:ArithmeticFunction ℝ)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q
 ∀ d s u δ:ℝ,0<d→d≤1→2< s→0<u→0<δ→∃ η>(0:ℝ),η≤u∧∃ K:ℕ,∀ᶠ x:ℝ in atTop,
 let z:=x^(d/s);let D:=(B z).prod id;let S:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter P
 ∀ b:Bool,let r:=if b then (-1:ℝ) else 1
 ∃ T:Finset (List ℕ),∃ f:List ℕ→ArithmeticFunction ℝ,T.card≤K∧
 (∀ i∈T,let w:=f i;V w (x^d)∧(∃ Q:Finset ℕ,2∉Q∧∀ n,w n≠0→pf n⊆Q)∧
 (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^d→∃ g h,V g Q∧V h R∧w=g*h)∧
 ∀ t:ℝ,0≤t→t≤d→∃ g h,V g (x^(t+1/2000000000))∧V h (x^(d-t))∧(∀ n,h n≠0→∀ p∈pf n,x^η≤(p:ℝ))∧w=g*h)∧
 ∀ m:ℕ,0< m→(m:ℝ)≤x^2→(∀ p∈pf m,x^u≤(p:ℝ))→
 r*(∑ p∈S with m∣p+2,if O ((p+2)/m) D then (1:ℝ) else 0)≤
 (r*(s*(exp (-γ)*(U ⌈s⌉₊ b s/s))/2)*(4*(∏' p:ℕ,if P p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*(x/(log x)^2)/d)+δ*(x/(log x)^2))*(1/(m:ℝ))+
 r*(∑ i∈T,∑ n∈Icc 1 ⌊x^d⌋₊,f i n*((∑ p∈S,if (p+2)%(m*n)=0 then (1:ℝ) else 0)-S.card/(φ (m*n):ℝ)))

def H4 : Prop :=
  (∃ M K:ℝ,∀ n:ℕ,2≤n→|(∑ p∈(range (n+1)).filter P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n)→let Z:=(∏' p:ℕ,if P p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1);1/2≤Z→
 ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→let d:=(2-4*a)/3-1/1000000
 let Q(x:ℝ):=(Icc 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>let r:ℝ:=q;P q∧x< r^3∧r^5≤(2*x)^2∧2*x< r^3∧r^5≤x^2∧a<log r/log x∧log r/log x≤b
 let S(x:ℝ):=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter P
 let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>P p∧2<p∧↑p<z
 let W:=ArithmeticFunction ℝ;let V(f:W)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q
 let R(x d η:ℝ)(w:W):=V w (x^d)∧(∃ Q:Finset ℕ,2∉Q∧∀ n,w n≠0→pf n⊆Q)∧(∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^d→∃ f g,V f Q∧V g R∧w=f*g)∧∀ t:ℝ,0≤t→t≤d→∃ f g,V f (x^(t+1/2000000000))∧V g (x^(d-t))∧(∀ n,g n≠0→∀ p∈pf n,x^η≤(p:ℝ))∧w=f*g
 let E(x d:ℝ)(w:W)(m:ℕ):=∑ n∈Icc 1 ⌊x^d⌋₊,w n*((∑ p∈S x,if (p+2)%(m*n)=0 then (1:ℝ) else 0)-(S x).card/(φ (m*n):ℝ))
 let c(x:ℝ):=x/(log x)^2
 (∀ η e:ℝ,0<η→0<e→∀ᶠ x:ℝ in atTop,∀ w,R x d η w→|∑ q∈Q x,E x d w q|≤e*c x)→
 let Y:=List (ℝ×ℝ);let L(T:Y):=d-(T.map Prod.snd).sum
 let u:ℝ:=1/2^170
 ∀ T:Y,T.length≤160→1/(8*2^T.length)≤L T→(∀ p∈T,u≤p.1∧p.1≤p.2∧p.2-p.1≤1/(2:ℝ)^200)→(∀ G p H,T=G++(p::H)→2*p.2≤L G)→
 let D:=L T
 let J (b:Bool):=if b then 0 else 2*exp γ
 let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>J b) (fun _ f b s=>J b+∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
 let M(x:ℝ):=4*Z*c x/D
 let r(b:Bool):=if b then (-1:ℝ) else 1
 let A(b:Bool)(s:ℝ):=r b*(s*(exp (-γ)*(U ⌈s⌉₊ b s/s))/2)
 let C (s x:ℝ)(m:ℕ):=∑ p∈S x with m*1∣p+2,if O ((p+2)/(m*1)) ((B (x^(D/s))).prod id) then (1:ℝ) else 0
 (∀ s>(2:ℝ),∀ δ>(0:ℝ),∃ η>(0:ℝ),η≤u∧∃ K:ℕ,∀ᶠ x:ℝ in atTop,∀ b:Bool,∃ I:Finset (List ℕ),∃ f:List ℕ→W,I.card≤K∧(∀ i∈I,R x D η (f i))∧∀ m:ℕ,0< m→(m:ℝ)≤x^2→(∀ p∈pf m,x^u≤(p:ℝ))→ r b*C s x m≤(A b s*M x+δ*c x)*(1/(m:ℝ))+r b*(∑ i∈I,E x D (f i) m))→
 ∀ b:Bool,∀ s:ℝ,(if b then 2 else 1)≤ s→s≤7→∀ e>(0:ℝ),∀ᶠ x:ℝ in atTop,let F(h:ℕ→ℝ):=∑ q∈Q x,T.foldr (fun p g n=>∑ r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
 r b*F (C s x)≤(A b s+e)*(M x*F (fun m=>1/(m:ℝ)))

section
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1.H1 := by
  intro strips assemble packet lift hJoint
  specialize strips hJoint
  specialize assemble (InversePhase.row_part hJoint)
  intro siegel bv ros pnt mertens Z hz
  have hm : (∃ M K:ℝ,∀ n:ℕ,2≤n→|(∑ p∈(range (n+1)).filter P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n) := by
    obtain ⟨M,K,_,mh⟩ := mertens
    refine ⟨M,K,fun n hn => ?_⟩
    have hf : (range (n+1)).filter Nat.Prime = (Ioc 0 n).filter Nat.Prime := by
      ext p
      simp only [mem_filter,mem_range,mem_Ioc,Nat.lt_succ_iff]
      exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
    rw [hf]
    exact (mh n hn).1
  have hz' : (1:ℝ)/2 ≤ Z := (by norm_num : (1:ℝ)/2 ≤ 66015/100000).trans hz
  have firstMark := strips (TailPrimeProduct.product_limit mertens) siegel
  clear strips siegel
  intro a b ha hab he hn
  refine Filter.Eventually.mono (assemble mertens hz' ros bv a b ha hab he hn ?_) ?_
  ·
    intro T ht hlevel hthin hsquare
    have ho := lift hm hz' a b ha hab he hn (by
      intro η ε hη hε
      filter_upwards [firstMark a b ha hab he hn η ε hη hε] with x hx
      intro w hw
      exact hx w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2) T ht hlevel hthin hsquare
    let D : ℝ := (2-4*a)/3-1/1000000-(T.map Prod.snd).sum
    have hp0 : (0:ℝ)<1/(8*2^T.length) := by positivity
    have hp : 0 < D := hp0.trans_le hlevel
    have hsum : 0 ≤ (T.map Prod.snd).sum := by
      refine List.sum_nonneg ?_
      intro y hy
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
      have hh := hthin p hp
      exact ((by positivity : (0:ℝ)≤1/(2:ℝ)^170)).trans (hh.1.trans hh.2.1)
    have hd' : D ≤ 1 := by unfold D; linarith only [ha,hsum]
    have hv := ho (fun s hs δ hδ => by
      have h := packet mertens pnt ros D s (1/(2:ℝ)^170) δ hp hd' hs (by positivity) hδ
      simpa only [mul_one] using h)
    simp only [mul_one,band_redundant] at hv ⊢
    exact hv
  · intro x hx
    simpa only [List.map_nil,List.sum_nil,List.foldr_nil,sub_zero,band_redundant] using hx
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1
