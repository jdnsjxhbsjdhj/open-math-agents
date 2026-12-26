import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib
open Filter Finset Real
open scoped Classical BigOperators Topology Interval

open _root_.Nat (Prime primeCounting)
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  (Tendsto (fun x:ℝ=>(Nat.primeCounting ⌊x⌋₊:ℝ)*log x/x) atTop (𝓝 1)) ∧
  (∃ M K:ℝ,∀ n:ℕ,2≤n→|(∑ p∈(range (n+1)).filter Nat.Prime,(1:ℝ)/p)-(log (log n)+M)|≤K/log n) ∧
  (0<(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)) ∧
  (∀ a b:ℝ,0<a→a<b→Tendsto (fun x:ℝ=>∑ q∈(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime,1/(q.totient:ℝ)) atTop (𝓝 (log (b/a)))) ∧
  (Tendsto (fun z:ℝ=>(∏ p∈(range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z),(1-1/((p:ℝ)-1)))*log z) atTop (𝓝 (2*(exp (-eulerMascheroniConstant)*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)))))

def H2 : Prop :=
  let γ:=eulerMascheroniConstant;let L:=log;let T:Filter ℝ:=atTop;let Z(x:ℝ):=x/(L x)^2;let Q(a b:ℝ):=(Ioc ⌊a⌋₊ ⌊b⌋₊).filter Prime;let O(z:ℝ):=(range (⌊z⌋₊+1)).filter (fun p=>Prime p∧2<p∧↑p<z);let A(b:Bool):ℝ:=if b then 0 else 2*exp γ;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1));let J:=(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1); ((Tendsto (fun x:ℝ=>(primeCounting ⌊x⌋₊:ℝ)*L x/x) T (𝓝 1))∧(∃ M K:ℝ,∀ n≥2,|(∑ p∈(range (n+1)).filter Prime,1/(p:ℝ))-(L (L n)+M)|≤K/L n)∧(0<J)∧(∀ a b:ℝ,0<a→a<b→Tendsto (fun x:ℝ=>∑ q∈Q (x^a) (x^b),1/(q.totient:ℝ)) T (𝓝 (L (b/a))))∧(Tendsto (fun z:ℝ=>(∏ p∈O z,(1-1/((p:ℝ)-1)))*L z) T (𝓝 (2*(exp (-γ)*J)))))→(let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s; (∀ b s,1≤ s→0≤G b s)∧∃ C>0,∀ S:BoundingSieve,let P:=S.prodPrimes.primeFactors; ∀ K≥2,(∀ x y:ℝ,2≤x→x≤y→(∏ p∈P.filter (fun p:ℕ=>x≤p∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤L y/L x*(1+K/L x))→∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P,(p:ℝ)<z)→let t:=L (⌈D⌉₊:ℝ);let s:=t/L z; 2≤ s→s^13≤t→exp 1≤t→∀ b:Bool,let V:=∏ p∈P,(1-S.nu p);let E:=exp (sqrt K)*t^(-(1/3:ℝ)); |(∑ u∈P.powerset,(if ↑(u.prod id)<D∧(∀ p∈u,let v:=u.filter (p≤·); v.card%2=(if b then 1 else 0)→↑(v.prod id)*(p:ℝ)^2<D) then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E)))→(let B(f:ArithmeticFunction ℝ)(u:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤u;let t:ℝ:=4/7-1/50000;let e:ℝ:=1/1000000; ∀ η r:ℝ,0<η→0<r→∀ᶠ x in T,∀ w,B w (x^t)→(∀ a d:ℝ,1/3-e≤a→a≤1/2+e→0≤d→d≤e→∃ f g,B f (x^(a-d))∧B g (x^(t-a+d+1/2000000000))∧(∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→let P:=Q x (2*x); |∑ d∈(Icc 1 ⌊x^t⌋₊).filter (fun d=>d.Coprime 2),w d*((∑ p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(Z x))→∀ a b:ℝ,1/10≤a→a<b→b≤1/9→let s:=10*(5/9-b); ∀ c>(exp (-γ)*(U ⌈s⌉₊ false s/s)*L (b/a)),∀ᶠ x in T,let z:=x^(1/10:ℝ);let D:=(O z).prod id;let P:=Q x (2*x); (∑ q∈Q (x^a) (x^b),∑ p∈P.filter (fun p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤ 20*J*c*(Z x)

section
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro density use ros discrepancy
  have h : (2:ℝ)*(1/2000000/10/100)/2 = 1/2000000000 := by norm_num
  exact use density ros (fun η r hη hr => by
    simpa only [h] using discrepancy η hη r hr)
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
