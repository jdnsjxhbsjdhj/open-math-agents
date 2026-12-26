import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1_H2_R2
import Mathlib
open Filter Finset Real
open scoped Classical BigOperators Topology Interval

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1_H2_R2_H4_R1

def H1 : Prop :=
  (Tendsto (fun x:ℝ=>(Nat.primeCounting ⌊x⌋₊:ℝ)*log x/x) atTop (𝓝 1)) ∧
  (∃ M K:ℝ,∀ n:ℕ,2≤n→|(∑ p∈(range (n+1)).filter Nat.Prime,(1:ℝ)/p)-(log (log n)+M)|≤K/log n) ∧
  (0<(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)) ∧
  (∀ a b:ℝ,0<a→a<b→Tendsto (fun x:ℝ=>∑ q∈(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime,1/(q.totient:ℝ)) atTop (𝓝 (log (b/a)))) ∧
  (Tendsto (fun z:ℝ=>(∏ p∈(range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z),(1-1/((p:ℝ)-1)))*log z) atTop (𝓝 (2*(exp (-eulerMascheroniConstant)*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)))))

def H2 : Prop :=
  let L:=log;let Q(a b:ℝ):=(Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime; let O(z:ℝ):=(range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z); let J:=(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1); let V(a b c:ℝ):=(∀ u:ℝ,c<u→∀ᶠ x:ℝ in atTop,let D:=(O (x^(1/10:ℝ))).prod id; (∑ q∈Q (x^a) (x^b),∑ p∈(Q x (2*x)).filter (fun p=>q∣p+2), if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤20*J*u*(x/(L x)^2)); let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant; let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1)); let F(a b d:ℝ):=(let s:=10*d; V a b (exp (-eulerMascheroniConstant)*(U ⌈s⌉₊ false s/s)*L (b/a))); (∀ a b d:ℝ,1/10≤a→a<b→1/5<d→(1/9≤b∧b≤2/7∧1/2≤b+d∧b≤d∧2*(b+d)-b≤1-2/50000∧2*(b+d)+3*b≤2-2/50000∧23*(b+d)+8*b≤16-23/50000∧23*(b+d)+16*b≤18-23/50000)→F a b d)→ F (2959/10360) (2/7) (99993/350000)→V (1/9) (2/7) (547307774460/1000000000000)

section
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1_H2_R2.H4 :=
  fun data prices => ⟨data,prices⟩

end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1_H2_R2_H4_R1
