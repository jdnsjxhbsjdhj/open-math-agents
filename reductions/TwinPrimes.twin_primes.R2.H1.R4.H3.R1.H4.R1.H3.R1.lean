import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1
import Mathlib

/-! The reciprocal totient density and the application of a fixed level in the terminal band. -/
open Filter Finset Real
open scoped Classical BigOperators Topology Interval

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H3_R1

def H1 : Prop :=
  (Tendsto (fun x:ℝ=>(Nat.primeCounting ⌊x⌋₊:ℝ)*log x/x) atTop (𝓝 1)) ∧
  (∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→
    let P:=(Ioc 0 n).filter Nat.Prime
    |(∑ p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
    ∃ E:ℝ,|E|≤K/log n∧(∏ p∈P,(1-(1:ℝ)/p))=exp (-eulerMascheroniConstant)*exp E/log n) ∧
  (0<20*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)) ∧
  (∀ a b:ℝ,0<a→a<b→Tendsto (fun x:ℝ=>∑ q∈(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime,1/(q.totient:ℝ)) atTop (𝓝 (log (b/a))))

def H2 : Prop :=
  ((Tendsto (fun x:ℝ=>(Nat.primeCounting ⌊x⌋₊:ℝ)*log x/x) atTop (𝓝 1)) ∧(∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→let P:=(Ioc 0 n).filter Nat.Prime
 |(∑ p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧∃ E:ℝ,|E|≤K/log n∧(∏ p∈P,(1-(1:ℝ)/p))=exp (-eulerMascheroniConstant)*exp E/log n) ∧(0<20*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)) ∧(∀ a b:ℝ,0<a→a<b→Tendsto (fun x:ℝ=>∑ q∈(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime,1/(q.totient:ℝ)) atTop (𝓝 (log (b/a)))))→(let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1));let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
 (∀ b s,1≤ s→0≤G b s)∧∃ C>0,∀ S:BoundingSieve,let P:=S.prodPrimes.primeFactors
 ∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→(∏ p∈P.filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P,(p:ℝ)<z)→let t:=log (⌈D⌉₊:ℝ);let s:=t/log z
 2≤ s→s^13≤t→exp 1≤t→∀ b:Bool,let V:=∏ p∈P,(1-S.nu p);let E:=exp (sqrt K)*t^(-(1/3:ℝ))
 |(∑ u∈P.powerset,(if ↑(u.prod id)<D∧(∀ p∈u,let v:=u.filter (p≤·);
 v.card%2=(if b then 1 else 0)→↑(v.prod id)*(p:ℝ)^2<D)
 then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E)))→(let t:ℝ:=499999/1000000
 ∀ r>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ w:ArithmeticFunction ℝ,(∀ n,|w n|≤1)→let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
 |∑ d∈(Icc 1 ⌊x^t⌋₊).filter (fun d=>d.Coprime 2),w d*((∑ p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(x/(log x)^2))→∀ c>(729/10000000:ℝ),∀ᶠ x:ℝ in atTop,let z:=x^(1/10:ℝ);let D:ℕ:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z)).prod id;let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
 (∑ q∈(Ioc ⌊x^(1/3-1/50000:ℝ)⌋₊ ⌊x^(1/3+1/10000000:ℝ)⌋₊).filter Nat.Prime,∑ p∈P.filter (fun p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤
 20*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*c*(x/(log x)^2)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1.H3 := by
  intro input estimate
  exact estimate input

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H3_R1
