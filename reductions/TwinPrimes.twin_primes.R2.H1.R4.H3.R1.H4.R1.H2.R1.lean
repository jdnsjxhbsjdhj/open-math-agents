import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1
import Mathlib

open Filter Finset Real
open scoped Classical BigOperators Topology Interval

open scoped Classical
open InversePhase renaming rowCost → ρ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1

def H1 : Prop :=
  (let t:ℝ:=4/7-1/50000;let e:ℝ:=1/1000000
 ∀ η>(0:ℝ),∀ r>(0:ℝ),∀ᶠ x:ℝ in atTop,let V(f:ArithmeticFunction ℝ)(a:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤x^a
 ∀ w,V w t→(∀ a d:ℝ,1/3-e≤a→a≤1/2+e→0≤d→d≤e→∃ f g,V f (a-d)∧V g (t-a+d+1/2000000000)∧(∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
 |∑ d∈(Icc 1 ⌊x^t⌋₊).filter (fun d=>d.Coprime 2),w d*((∑ p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(x/(log x)^2))→let c:ℝ:=1/2000000000
 ∀ a b:ℝ,2/7≤a→a<b→b≤1/3-1/50000→b-a≤1/100000000→∀ η ε:ℝ,0<η→0<ε→∀ᶠ x:ℝ in atTop,let l:=4/7-1/50000-b;let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime;let S:=(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime;let V(f:ArithmeticFunction ℝ)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q
 ∀ w:ArithmeticFunction ℝ,V w (x^l)→(∃ Q:Finset ℕ,2∉Q∧∀ n,w n≠0→n.primeFactors⊆Q)→(∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^l→∃ f g,V f Q∧V g R∧w=f*g)→(∀ u:ℝ,0≤u→u≤l→∃ f g,V f (x^(u+c))∧V g (x^(l-u))∧(∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→|∑ q∈S,∑ n∈Icc 1 ⌊x^l⌋₊,w n*((∑ p∈P,if (p+2)%(q*n)=0 then (1:ℝ) else 0)-P.card/((q*n).totient:ℝ))|≤ε*(x/(log x)^2)

def H2 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1));let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
 (∀b s,1≤ s→0≤G b s)∧∃C>0,∀S:BoundingSieve,let P:=S.prodPrimes.primeFactors
 ∀K:ℝ,2≤K→(∀x y:ℝ,2≤x→x≤y→(∏p∈P.filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→∀D z:ℝ,1<D→1<z→z≤D→(∀p∈P,(p:ℝ)<z)→let t:=log (⌈D⌉₊:ℝ);let s:=t/log z
 2≤ s→s^13≤t→exp 1≤t→∀b:Bool,let V:=∏p∈P,(1-S.nu p);let E:=exp (sqrt K)*t^(-(1/3:ℝ))
 |(∑u∈P.powerset,(if ↑(u.prod id)<D∧(∀p∈u,let v:=u.filter (p≤·);
 v.card%2=(if b then 1 else 0)→↑(v.prod id)*(p:ℝ)^2<D)
 then (-1:ℝ)^u.card else 0)*∏p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E)))→(∀t<(1/2:ℝ),∀A≥(1:ℝ),∃c>(0:ℝ),∀x≥(3:ℝ),(∑q∈Icc 1 ⌊x^t⌋₊,⨆a:(ZMod q)ˣ,|({p:ℕ|p.Prime∧(p:ZMod q)=a∧p≤x}.ncard:ℝ)-(Nat.primeCounting ⌊x⌋₊:ℝ)/q.totient|)≤c*x/(log x)^A)→(let c:ℝ:=1/2000000000
 ∀a b:ℝ,2/7≤a→a<b→b≤1/3-1/50000→b-a≤1/100000000→∀η ε:ℝ,0<η→0<ε→∀ᶠ x:ℝ in atTop,let l:=4/7-1/50000-b;let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime;let S:=(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime;let V(f:ArithmeticFunction ℝ)(Q:ℝ):=(∀n,|f n|≤1)∧∀n,f n≠0→(n:ℝ)≤Q
 ∀w:ArithmeticFunction ℝ,V w (x^l)→(∃Q:Finset ℕ,2∉Q∧∀n,w n≠0→n.primeFactors⊆Q)→(∀Q R:ℝ,1≤Q→1≤R→Q*R=x^l→∃f g,V f Q∧V g R∧w=f*g)→(∀u:ℝ,0≤u→u≤l→∃f g,V f (x^(u+c))∧V g (x^(l-u))∧(∀n,g n≠0→∀p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→|∑q∈S,∑n∈Icc 1 ⌊x^l⌋₊,w n*((∑p∈P,if (p+2)%(q*n)=0 then (1:ℝ) else 0)-P.card/((q*n).totient:ℝ))|≤ε*(x/(log x)^2))→∀c>(115837045/1000000000:ℝ),∀ᶠ x:ℝ in atTop,let z:=x^(1/10:ℝ);let D:ℕ:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z)).prod id;let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
 (∑q∈(Ioc ⌊x^(2/7:ℝ)⌋₊ ⌊x^(1/3-1/50000:ℝ)⌋₊).filter Nat.Prime,∑p∈P.filter (fun p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤
 20*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*c*(x/(log x)^2)

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1.H2 := by
  intro firstMark finish hRows
  specialize finish hRows
  intro ros bv primes
  exact finish ros bv (firstMark primes)

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1
