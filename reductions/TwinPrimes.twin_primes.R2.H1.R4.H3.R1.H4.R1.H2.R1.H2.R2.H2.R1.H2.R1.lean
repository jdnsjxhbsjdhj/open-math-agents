import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1
import Mathlib

open Real renaming eulerMascheroniConstant → γ
open _root_.Nat renaming Prime → P
open _root_.Nat renaming Coprime → O
open _root_.Nat renaming primeFactors → pf
open _root_.Nat renaming totient → φ
open Filter Finset Real
open scoped Classical BigOperators Topology Interval
open scoped Classical
open InversePhase renaming rowCost → ρ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  (∃ M K:ℝ,∀ n:ℕ,2≤n→|(∑ p∈(range (n+1)).filter Nat.Prime,(1:ℝ)/p)-(log (log n)+M)|≤K/log n)→
 ∀ a b:ℝ,2/7≤a→a<b→b≤1/3-1/50000→b-a≤1e-8→let d:=4/7-1/50000-b
 let P(x:ℝ):=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime;let Q(x:ℝ):=(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime
 let E:=List (ℝ×ℝ);let L(T:E):=d-(T.map Prod.snd).sum
 let A(T:E):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀ p∈T,1/(2:ℝ)^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/(2:ℝ)^200)∧∀ S p R,T=S++(p::R)→2*p.2≤L S
 let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>p.Prime∧2<p∧↑p<z
 let F(T:E)(x:ℝ)(h:ℕ→ℝ):=∑ q∈Q x,T.foldr (fun p g n=>∑ r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
 let C (T:E)(x z:ℝ)(k:ℕ):=F T x fun n=>∑ p∈(P x).filter (fun p=>n*k∣p+2),if ((p+2)/(n*k)).Coprime ((B z).prod id) then (1:ℝ) else 0
 let M (T:E)(x:ℝ):=4*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*(x/(log x)^2)/L T*F T x (fun q=>1/(q:ℝ))
 let J (b:Bool):=if b then 0 else 2*exp eulerMascheroniConstant
 let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>J b) (fun _ f b s=>J b+∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
 let V (b:Bool)(t:ℝ):=exp (-eulerMascheroniConstant)*(U ⌈t⌉₊ b t/t)
 (∀ T,A T→∀ b:Bool,∀ t:ℝ,(if b then 2 else 1)≤t→t≤7→∀ e>(0:ℝ),∀ᶠ x:ℝ in atTop,let r:=if b then (-1:ℝ) else 1;r*C T x (x^(L T/t)) 1≤(r*(t*V b t/2)+e)*M T x)→
 (∀ T,A T→∀ s S:ℝ,9/4≤ s→s≤ S→S≤4→∀ e>(0:ℝ),∀ᶠ x:ℝ in atTop,let w:=x^(L T/S);let z:=x^(L T/s);let H:=S/s
 let G (i:ℕ):=1+(H-1)*i/32
 C T x z 1≤C T x w 1-(∑ q∈B z\B w,C T x w q)/2+
 (S/(2*(6099979/10500000))*(∑ i∈range 32,V false (9999/10000*((5/2*s-1)*H/G (i+1)-2))*(∫ v in G i..G (i+1),log v*log (H/v)/v^2))+e)*M T x)→
 let R (i:ℕ):=((0x246f254c261f270d280c29012a0c2b2a2c3e2d5b2e932fc130e33233337634ae35f5374b389439d03b2a3c803dc93f04405f41b042f14424456f46b447e9490d4a364b684c884d974e934fa650aa519b52785344542554f055a6564656ce576b >>> (16*((i-477)/2)))%65536)-(if i=545∨i=553∨i=565 then 1 else 0)
 ∀ i:ℕ,477≤ i→i≤572→4/7-1/50000-(i:ℝ)/2000≤a→∀ e>(0:ℝ),∀ᶠ x:ℝ in atTop,C [] x (x^(1/10:ℝ)) 1≤(1-(R i:ℝ)/1000000+e)*M [] x

def H2 : Prop :=
  (∃ M K:ℝ,∀ n:ℕ,2≤n→|(∑ p∈(range (n+1)).filter P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n)→let Z:=(∏' p:ℕ,if P p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1);1/2≤Z→
 ∀ a b:ℝ,2/7≤a→a<b→b≤1/3-1/50000→b-a≤1e-8→let d:=4/7-1/50000-b
 let Q(x:ℝ):=(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter P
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

def H3 : Prop :=
  let A(b:Bool):ℝ:=if b then 0 else 2*exp γ;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
 let Z:=(∏' p:ℕ,if P p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1);let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>P p∧2<p∧↑p<z
 (∃ M K:ℝ,∀ n:ℕ,2≤n→|(∑ p∈(range (n+1)).filter P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n)∧(Tendsto (fun x:ℝ=>(Nat.primeCounting ⌊x⌋₊:ℝ)*log x/x) atTop (𝓝 1))∧(Tendsto (fun z:ℝ=>(∏ p∈B z,(1-1/((p:ℝ)-1)))*log z) atTop (𝓝 (2*(exp (-γ)*Z))))∧(1/2≤Z)∧((let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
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
 (r*(s*(exp (-γ)*(U ⌈s⌉₊ b s/s))/2)*(4*Z*(x/(log x)^2)/d)+δ*(x/(log x)^2))*(1/(m:ℝ))+
 r*(∑ i∈T,∑ n∈Icc 1 ⌊x^d⌋₊,f i n*((∑ p∈S,if (p+2)%(m*n)=0 then (1:ℝ) else 0)-S.card/(φ (m*n):ℝ))))

def H4 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  let A(b:Bool):ℝ:=if b then 0 else 2*exp γ;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (λ b _=>A b) (λ _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
(let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
 (∀b s,1≤ s→0≤G b s)∧∃C>0,∀S:BoundingSieve,let P:=pf S.prodPrimes
 ∀K:ℝ,2≤K→(∀x y:ℝ,2≤x→x≤y→(∏p∈P.filter (λ p:ℕ=>x≤↑p∧↑p<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→∀D z:ℝ,1<z→z≤D→(∀p∈P,↑p<z)→let t:=log ↑⌈D⌉₊;let s:=t/log z
 2≤ s→s^13≤t→exp 1≤t→∀b:Bool,let V:=∏p∈P,(1-S.nu p);let E:=exp (√K)*t^(-(1/3:ℝ))
 |(∑u∈P.powerset,(if ↑(u.prod id)<D∧(∀p∈u,let v:=u.filter (p≤·);
 v.card%2=(if b then 1 else 0)→↑(v.prod id)*↑p^2<D)
 then (-1:ℝ)^u.card else 0)*∏p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E)))→(∀t<(1/2:ℝ),∀A≥(1:ℝ),∃c>(0:ℝ),∀x≥(3:ℝ),(∑q∈Icc 1 ⌊x^t⌋₊,⨆a:(ZMod q)ˣ,|({p:ℕ|p.Prime∧(p:ZMod q)=a∧p≤x}.ncard:ℝ)-(Nat.primeCounting ⌊x⌋₊:ℝ)/q.totient|)≤c*x/(log x)^A)→∀a b:ℝ,2/7≤a→a<b→b≤1/3-1/50000→b-a≤1e-8→let d:=4/7-1/50000-b
 let J(x y:ℝ):=(Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime;let P x:=J x (2*x);let Q x:=J (x^a) (x^b)
 let E:=List (ℝ×ℝ);let L(T:E):=d-(T.map Prod.snd).sum
 let A(T:E):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀p∈T,1/(2:ℝ)^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/(2:ℝ)^200)∧∀S p R,T=S++(p::R)→2*p.2≤L S
 let B(z:ℝ):=(range (⌊z⌋₊+1)).filter λ p:ℕ=>p.Prime∧2<p∧↑p<z
 let F(T:E)(x:ℝ)(h:ℕ→ℝ):=∑q∈Q x,T.foldr (λ p g n=>∑r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
 let C (T:E)(x z:ℝ)(k:ℕ):=F T x λ n=>∑p∈P x with n*k∣p+2,if ((p+2)/(n*k)).Coprime ((B z).prod id) then (1:ℝ) else 0
 let M (T:E)(x:ℝ):=4*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/(↑p-1)^2 else 1)*(x/(log x)^2)/L T*F T x (λ q=>1/(q:ℝ))
 let V(t:ℝ):=exp (-γ)*(U ⌈t⌉₊ false t/t)
 ∀T,∀s S e:ℝ,A T→9/4≤ s→s≤S→S≤4→0<e→∀ᶠ x:ℝ in atTop,let w:=x^(L T/S);let z:=x^(L T/s);let H:=S/s
 let G (i:ℕ):=1+(H-1)*i/32
 C T x z 1≤C T x w 1-(∑q∈B z\B w,C T x w q)/2+
 (S/(2*(6099979/10500000))*(∑i∈range 32,V (9999/10000*((5/2*s-1)*H/G (i+1)-2))*(∫ v in G i..G (i+1),log v*log (H/v)/v^2))+e)*M T x

section
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem credits : ∀ j : Fin 96, (fun i:ℕ=>((0x246f254c261f270d280c29012a0c2b2a2c3e2d5b2e932fc130e33233337634ae35f5374b389439d03b2a3c803dc93f04405f41b042f14424456f46b447e9490d4a364b684c884d974e934fa650aa519b52785344542554f055a6564656ce576b >>> (16*((i-477)/2)))%65536)-(if i=545∨i=553∨i=565 then 1 else 0)) (477+j.val) =
    (fun i:ℕ=>(0x246f246f254c254c261f261f270d270c280c280c290129012a0c2a0c2b2a2b2a2c3e2c3e2d5b2d5a2e932e932fc12fc130e330e3323332323376337634ae34ae35f535f5374b374b3894389439d039d03b2a3b2a3c803c803dc93dc93f043f04405f405f41b041b042f142f144244424456f456f46b446b447e947e9490d490d4a364a364b684b684c884c884d974d974e934e934fa64fa650aa50aa519b519b52785278534453445425542554f054f055a655a65646564656ce56ce576b576b >>> (16*(i-477)))%65536) (477+j.val) := by decide +kernel

private theorem normalize {c v d e m s : ℝ} (hd : d ≠ 0) :
    (1-v+5*d*e)*(4*c*s/d*m) = 20*c*(((1-v)/(5*d)+e)*m)*s := by
  field_simp [hd]
  <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem fed (numerical : H1) (lift : H2) (angular : (
  ∀ a b:ℝ,2/7≤a→a<b→b≤1/3-1/50000→b-a≤1e-8→let d:=4/7-1/50000-b
   let P(x:ℝ):=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime;let Q(x:ℝ):=(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime
   let E:=List (ℝ×ℝ);let L(T:E):=d-(T.map Prod.snd).sum
   let A(T:E):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀ p∈T,1/(2:ℝ)^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/(2:ℝ)^200)∧∀ S p R,T=S++(p::R)→2*p.2≤L S
   let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>p.Prime∧2<p∧↑p<z
   let F(T:E)(x:ℝ)(h:ℕ→ℝ):=∑ q∈Q x,T.foldr (fun p g n=>∑ r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
   let C (T:E)(x z:ℝ)(k:ℕ):=F T x fun n=>∑ p∈(P x).filter (fun p=>n*k∣p+2),if ((p+2)/(n*k)).Coprime ((B z).prod id) then (1:ℝ) else 0
   let M (T:E)(x:ℝ):=4*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*(x/(log x)^2)/L T*F T x (fun q=>1/(q:ℝ))
   let J (b:Bool):=if b then 0 else 2*exp eulerMascheroniConstant
   let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>J b) (fun _ f b s=>J b+∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
   let V (b:Bool)(t:ℝ):=exp (-eulerMascheroniConstant)*(U ⌈t⌉₊ b t/t)
   ∀ T,A T→∀ s S:ℝ,9/4≤ s→s≤ S→S≤4→∀ e>(0:ℝ),∀ᶠ x:ℝ in atTop,let w:=x^(L T/S);let z:=x^(L T/s);let H:=S/s
   let G (i:ℕ):=1+(H-1)*i/32
   C T x z 1≤C T x w 1-(∑ q∈B z\B w,C T x w q)/2+
   (S/(2*(6099979/10500000))*(∑ i∈range 32,V false (9999/10000*((5/2*s-1)*H/G (i+1)-2))*(∫ v in G i..G (i+1),log v*log (H/v)/v^2))+e)*M T x
)) : (
  (∃ M K:ℝ,∀ n:ℕ,2≤n→|(∑ p∈(range (n+1)).filter P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n)→let Z:=(∏' p:ℕ,if P p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1);1/2≤Z→
   let S(x:ℝ):=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter P
   let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>P p∧2<p∧↑p<z
   let W:=ArithmeticFunction ℝ;let V(f:W)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q
   let R(x d η:ℝ)(w:W):=V w (x^d)∧(∃ Q:Finset ℕ,2∉Q∧∀ n,w n≠0→pf n⊆Q)∧(∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^d→∃ f g,V f Q∧V g R∧w=f*g)∧∀ t:ℝ,0≤t→t≤d→∃ f g,V f (x^(t+1/2000000000))∧V g (x^(d-t))∧(∀ n,g n≠0→∀ p∈pf n,x^η≤(p:ℝ))∧w=f*g
   let E(x d:ℝ)(w:W)(m:ℕ):=∑ n∈Icc 1 ⌊x^d⌋₊,w n*((∑ p∈S x,if (p+2)%(m*n)=0 then (1:ℝ) else 0)-(S x).card/(φ (m*n):ℝ))
   let c(x:ℝ):=x/(log x)^2
   let A(b:Bool):ℝ:=if b then 0 else 2*exp γ;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
   let C (x z:ℝ)(m:ℕ):=∑ p∈S x with m∣p+2,if O ((p+2)/m) ((B z).prod id) then (1:ℝ) else 0
   let M(x d:ℝ):=4*Z*c x/d
   let u:ℝ:=1/2^170
   (∀ d s δ:ℝ,0<d→d≤1→2< s→0<δ→∃ η>(0:ℝ),η≤u∧∃ K:ℕ,∀ᶠ x:ℝ in atTop,∀ b:Bool,let r:=if b then (-1:ℝ) else 1
   ∃ I:Finset (List ℕ),∃ f:List ℕ→W,I.card≤K∧(∀ i∈I,R x d η (f i))∧∀ m:ℕ,0< m→(m:ℝ)≤x^2→(∀ p∈pf m,x^u≤(p:ℝ))→ r*C x (x^(d/s)) m≤(r*(s*(exp (-γ)*(U ⌈s⌉₊ b s/s))/2)*M x d+δ*c x)*(1/(m:ℝ))+r*(∑ i∈I,E x d (f i) m))→
   ∀ a b:ℝ,2/7≤a→a<b→b≤1/3-1/50000→b-a≤1e-8→let d:=4/7-1/50000-b
   let Q(x:ℝ):=(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter P
   (∀ η e:ℝ,0<η→0<e→∀ᶠ x:ℝ in atTop,∀ w,R x d η w→|∑ q∈Q x,E x d w q|≤e*c x)→
   let G:=fun i:ℕ=>((0x246f254c261f270d280c29012a0c2b2a2c3e2d5b2e932fc130e33233337634ae35f5374b389439d03b2a3c803dc93f04405f41b042f14424456f46b447e9490d4a364b684c884d974e934fa650aa519b52785344542554f055a6564656ce576b >>> (16*((i-477)/2)))%65536)-(if i=545∨i=553∨i=565 then 1 else 0)
   ∀ i:ℕ,477≤ i→i≤572→4/7-1/50000-(i:ℝ)/2000≤a→∀ e>(0:ℝ),∀ᶠ x:ℝ in atTop,
   (∑ q∈Q x,C x (x^(1/10:ℝ)) q)≤(1-(G i:ℝ)/1000000+e)*(M x d*(∑ q∈Q x,1/(q:ℝ)))
) := by
  intro hm Z hz S B W V R E c A U C M u packet a b ha hab hb hn d Q hf G i hi hj hlevel e he
  have h := numerical hm a b ha hab hb hn (by
    intro T ht
    refine lift hm hz a b ha hab hb hn hf T ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 ?_
    let D := d-(T.map Prod.snd).sum
    have hp : 0 < D := lt_of_lt_of_le (by positivity) ht.2.1
    have hsum : 0 ≤ (T.map Prod.snd).sum := by
      refine List.sum_nonneg ?_
      intro y hy
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
      have h := ht.2.2.1 p hp
      exact le_trans (by positivity) (h.1.trans h.2.1)
    have hd : d ≤ 1 := by unfold d; linarith only [ha,hab]
    have htop : D ≤ 1 := (sub_le_self d hsum).trans hd
    intro s hs δ hδ
    have h := packet D s δ hp htop hs hδ
    simpa only [C,mul_one] using h) (angular a b ha hab hb hn) i hi hj hlevel e he
  filter_upwards [h] with x hx
  simp only [List.map_nil,List.sum_nil,List.foldr_nil,sub_zero,mul_one] at hx
  exact hx


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1.H2 := by
  classical
  intro numerical lift point angular hRows
  specialize angular hRows
  intro ros bv
  obtain ⟨hm,hp,hlim,hz,single⟩ := point
  have ordinary := single (by
    obtain ⟨hpos,C,hC,h⟩ := ros
    refine ⟨hpos,C,hC,?_⟩
    dsimp only at h ⊢
    intro B K hK hdim D z _ hz hzD hcut hs hbudget hlog b
    exact h B K hK hdim D z hz hzD hcut hs hbudget hlog b)
  have panels := fed numerical lift (by
    intro a b ha hab hb hn
    dsimp only
    intro T ht s S hs hss hS e he
    exact angular ros bv a b ha hab hb hn T s S e ht hs hss hS he)
  have pane := panels hm hz (fun d s δ hd hd' hs hδ =>
    ordinary d s (1/(2:ℝ)^170) δ hd hd' hs (by positivity) hδ)
  let R : ℕ → ℕ := fun i : ℕ =>(0x246f246f254c254c261f261f270d270c280c280c290129012a0c2a0c2b2a2b2a2c3e2c3e2d5b2d5a2e932e932fc12fc130e330e3323332323376337634ae34ae35f535f5374b374b3894389439d039d03b2a3b2a3c803c803dc93dc93f043f04405f405f41b041b042f142f144244424456f456f46b446b447e947e9490d490d4a364a364b684b684c884c884d974d974e934e934fa64fa650aa50aa519b519b52785278534453445425542554f054f055a655a65646564656ce56ce576b576b >>> (16*(i-477)))%65536
  refine ⟨R,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  dsimp only
  intro i hi a b ha hab hb hw hlevel
  intro marked e he
  obtain ⟨hi₀,hi₁⟩ := mem_Icc.mp hi
  have h := pane a b ha hab hb hw (by
    intro η ε hη hε
    filter_upwards [marked η ε hη hε] with x hx
    intro w hw
    obtain ⟨hV,⟨S,hno,hSupport⟩,hF,hD⟩ := hw
    have hh : (5e-10:ℝ)=1/2000000000 := by norm_num
    simp only [hh] at hx
    exact hx w hV (fun n hn hp => hno (hSupport n hn hp)) hF hD)
    i hi₀ hi₁ (by linarith only [hlevel]) e he
  let G := fun i:ℕ=>((0x246f254c261f270d280c29012a0c2b2a2c3e2d5b2e932fc130e33233337634ae35f5374b389439d03b2a3c803dc93f04405f41b042f14424456f46b447e9490d4a364b684c884d974e934fa650aa519b52785344542554f055a6564656ce576b >>> (16*((i-477)/2)))%65536)-(if i=545∨i=553∨i=565 then 1 else 0)
  have hg := credits ⟨i-477,by omega⟩
  change G (477+(i-477)) = R (477+(i-477)) at hg
  rw [show 477+(i-477) = i by omega] at hg
  filter_upwards [h] with x hx
  let W : ℝ := 4*(∏' p:ℕ,if p.Prime ∧ 2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)
  let X : ℝ := x/(log x)^2
  let D : ℝ := 4/7-1/50000-b
  let V : ℝ := ∑ q∈(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime,1/(q:ℝ)
  have hc : ((G i : ℕ):ℝ)=((R i:ℕ):ℝ) := congrArg (fun z:ℕ=>(z:ℝ)) hg
  have normed : _ ≤ (1-((G i:ℕ):ℝ)/1000000+e)*(W*X/D*V) := hx
  have pay : (1-((G i:ℕ):ℝ)/1000000+e)*(W*X/D*V) =
      (W*(1-((R i:ℕ):ℝ)/1000000+e)/D*V)*X := by
    rw [hc]
    ring
  exact normed.trans_eq pay

end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1
