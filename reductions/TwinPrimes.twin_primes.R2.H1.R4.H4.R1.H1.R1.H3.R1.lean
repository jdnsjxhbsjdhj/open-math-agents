import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1
import Mathlib
/- Deduce the odd-factor limit from the Mertens data, then form single-mark estimates. -/
open Real renaming eulerMascheroniConstant → γ
open _root_.Nat renaming Prime → P
open _root_.Nat renaming Coprime → O
open _root_.Nat renaming primeFactors → pf
open _root_.Nat renaming totient → φ
open Filter Finset Real
open scoped Classical BigOperators Topology Interval
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H3_R1

def H1 : Prop :=
 (∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→
 let P:=(Ioc 0 n).filter Nat.Prime
 |(∑ p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
 ∃ E:ℝ,|E|≤K/log n∧(∏ p∈P,(1-(1:ℝ)/p))=exp (-γ)*exp E/log n)→let Z:=(∏' p:ℕ,if P p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1);let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>P p∧2<p∧↑p<z
 (∃ M K:ℝ,∀ n:ℕ,2≤n→|(∑ p∈(range (n+1)).filter P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n)∧(Tendsto (fun z:ℝ=>(∏ p∈B z,(1-1/((p:ℝ)-1)))*log z) atTop (𝓝 (2*(exp (-γ)*Z))))

def H2 : Prop :=
 let A(b:Bool):ℝ:=if b then 0 else 2*exp γ;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
 let Z:=(∏' p:ℕ,if P p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1);let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>P p∧2<p∧↑p<z
 (∃ M K:ℝ,∀ n:ℕ,2≤n→|(∑ p∈(range (n+1)).filter P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n)→(Tendsto (fun x:ℝ=>(Nat.primeCounting ⌊x⌋₊:ℝ)*log x/x) atTop (𝓝 1))→(Tendsto (fun z:ℝ=>(∏ p∈B z,(1-1/((p:ℝ)-1)))*log z) atTop (𝓝 (2*(exp (-γ)*Z))))→(let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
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
 r*(∑ i∈T,∑ n∈Icc 1 ⌊x^d⌋₊,f i n*((∑ p∈S,if (p+2)%(m*n)=0 then (1:ℝ) else 0)-S.card/(φ (m*n):ℝ)))

section
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1.H3 := by
  refine fun limits points mertens pnt ros => ?_
  obtain ⟨hm,ho⟩ := limits mertens
  exact points hm pnt ho ros
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H3_R1
