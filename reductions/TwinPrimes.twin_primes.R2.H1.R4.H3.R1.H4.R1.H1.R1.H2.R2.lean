import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1
import Mathlib
open Filter Finset Real
open scoped Classical BigOperators Topology Interval

open _root_.Nat (Prime primeCounting)
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1_H2_R2


set_option maxHeartbeats 3500000 in
private theorem full_inner (h : let A:=ArithmeticFunction ℝ
  let B(w:A):=∀ n,|w n|≤1
  let e:ℝ:=1/1000000
  ∀ t:ℝ,t≤8/13→∀ η>(0:ℝ),∀ r>(0:ℝ),∀ᶠ x:ℝ in atTop,
  let V(f:A)(a:ℝ):=B f∧∀ n,f n≠0→(n:ℝ)≤x^a
  ∀ w:A,B w→
  (t=499999/1000000∨(t=4/7-1/50000∧V w t∧∀ a d:ℝ,1/3-e≤a→a≤1/2+e→0≤d→d≤e→
  ∃ f g,V f (a-d)∧V g (t-a+d+1/2000000000)∧
  (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)∨
  (1/2≤t∧∀ a d:ℝ,0<d→d≤e→d≤a→a≤1/3+e→∃ m:ℝ,
  let l:=a-d
  let v:=t-m-l
  let u:=t+d
  1/9≤ m∧m≤2/7∧0≤v∧t-m≤4/9∧2*u-m≤1-1/30000∧2*u+3*m≤2-1/30000∧
  23*u+8*m≤16-1/2500∧23*u+16*m≤18-1/2500∧∃ f g h,V f l∧V g m∧V h v∧w=f*g*h))→
  let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  |∑ d∈(Icc 1 ⌊x^t⌋₊).filter (fun d=>d.Coprime 2),
  w d*((∑ p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(x/(log x)^2)) :
    (let B(f:ArithmeticFunction ℝ)(u:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤u
   let t:ℝ:=4/7-1/50000
   let e:ℝ:=1/1000000
   ∀ η>(0:ℝ),∀ r>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ w,B w (x^t)→
   (∀ a d:ℝ,1/3-e≤a→a≤1/2+e→0≤d→d≤e→
    ∃ f g,B f (x^(a-d))∧B g (x^(t-a+d+2*(1/2000000/10/100)/2))∧
      (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→
   let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
   |∑ d∈(Icc 1 ⌊x^t⌋₊).filter (fun d=>d.Coprime 2),
    w d*((∑ p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(x/(log x)^2)) := by
  dsimp only at h ⊢
  intro η hη ξ hξ
  filter_upwards [h (4/7-1/50000) (by norm_num) η hη ξ hξ] with x hx
  intro w hw hsplit
  apply hx w hw.1
  refine Or.inr (Or.inl ⟨rfl,hw,?_⟩)
  rw [show (1:ℝ)/2000000000 = 2*(1/2000000/10/100)/2 by norm_num]
  exact hsplit

def H1 : Prop :=
  (let A:=ArithmeticFunction ℝ;let B(w:A):=∀ n,|w n|≤1;let e:ℝ:=1/1000000
  ∀ t:ℝ,t≤8/13→∀ η>(0:ℝ),∀ r>(0:ℝ),∀ᶠ x:ℝ in atTop,let V(f:A)(a:ℝ):=B f∧∀ n,f n≠0→(n:ℝ)≤x^a
  ∀ w:A,B w→(t=499999/1000000∨(t=4/7-1/50000∧V w t∧∀ a d:ℝ,1/3-e≤a→a≤1/2+e→0≤d→d≤e→∃ f g,V f (a-d)∧V g (t-a+d+1/2000000000)∧(∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)∨
  (1/2≤t∧∀ a d:ℝ,0<d→d≤e→d≤a→a≤1/3+e→∃ m:ℝ,let l:=a-d;let v:=t-m-l;let u:=t+d
  1/9≤ m∧m≤2/7∧0≤v∧t-m≤4/9∧2*u-m≤1-1/30000∧2*u+3*m≤2-1/30000∧23*u+8*m≤16-1/2500∧23*u+16*m≤18-1/2500∧∃ f g h,V f l∧V g m∧V h v∧w=f*g*h))→let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  |∑ d∈(Icc 1 ⌊x^t⌋₊).filter (fun d=>d.Coprime 2),w d*((∑ p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(x/(log x)^2))→let Q(a b:ℝ):=(Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
  ∀ a b d:ℝ,1/10≤a→a<b→(1/9≤b∧b≤2/7∧1/2≤b+d∧b≤d∧2*(b+d)-b≤1-2/50000∧2*(b+d)+3*b≤2-2/50000∧23*(b+d)+8*b≤16-23/50000∧23*(b+d)+16*b≤18-23/50000)→∀ r>(0:ℝ),∀ᶠ x:ℝ in atTop,let V(w:ArithmeticFunction ℝ)(D:ℝ):=(∀ n,|w n|≤1)∧∀ n,w n≠0→(n:ℝ)≤D;let P:=Q x (2*x);let z:=x^(1/10:ℝ)
  ∀ w,V w (x^d)→(∀ n,w n≠0→∀ p∈n.primeFactors,2<p∧(p:ℝ)<z)→(∀ U L:ℝ,1≤U→1≤L→U*L=x^d→∃ f g,V f U∧V g L∧w=f*g)→|∑ q∈Q (x^a) (x^b),∑ n∈Icc 1 ⌊x^d⌋₊,w n*((∑ p∈P,if (p+2)%(q*n)=0 then (1:ℝ) else 0)-P.card/((q*n).totient:ℝ))|≤r*(x/(log x)^2)

def H2 : Prop :=
  let γ:=eulerMascheroniConstant;let L:=log;let T:Filter ℝ:=atTop;let Z(x:ℝ):=x/(L x)^2;let Q(a b:ℝ):=(Ioc ⌊a⌋₊ ⌊b⌋₊).filter Prime;let O(z:ℝ):=(range (⌊z⌋₊+1)).filter (fun p=>Prime p∧2<p∧↑p<z);let A(b:Bool):ℝ:=if b then 0 else 2*exp γ;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1));let J:=(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1); ((Tendsto (fun x:ℝ=>(primeCounting ⌊x⌋₊:ℝ)*L x/x) T (𝓝 1))∧(∃ M K:ℝ,∀ n≥2,|(∑ p∈(range (n+1)).filter Prime,1/(p:ℝ))-(L (L n)+M)|≤K/L n)∧(0<J)∧(∀ a b:ℝ,0<a→a<b→Tendsto (fun x:ℝ=>∑ q∈Q (x^a) (x^b),1/(q.totient:ℝ)) T (𝓝 (L (b/a))))∧(Tendsto (fun z:ℝ=>(∏ p∈O z,(1-1/((p:ℝ)-1)))*L z) T (𝓝 (2*(exp (-γ)*J)))))→(let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s; (∀ b s,1≤ s→0≤G b s)∧∃ C>0,∀ S:BoundingSieve,let P:=S.prodPrimes.primeFactors; ∀ K≥2,(∀ x y:ℝ,2≤x→x≤y→(∏ p∈P.filter (fun p:ℕ=>x≤p∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤L y/L x*(1+K/L x))→∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P,(p:ℝ)<z)→let t:=L (⌈D⌉₊:ℝ);let s:=t/L z; 2≤ s→s^13≤t→exp 1≤t→∀ b:Bool,let V:=∏ p∈P,(1-S.nu p);let E:=exp (sqrt K)*t^(-(1/3:ℝ)); |(∑ u∈P.powerset,(if ↑(u.prod id)<D∧(∀ p∈u,let v:=u.filter (p≤·); v.card%2=(if b then 1 else 0)→↑(v.prod id)*(p:ℝ)^2<D) then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E)))→∀ a b d:ℝ,1/10≤a→a<b→1/5<d→(let B(f:ArithmeticFunction ℝ)(u:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤u; ∀ r>(0:ℝ),∀ᶠ x in T,let P:=Q x (2*x);let z:=x^(1/10:ℝ); ∀ w,B w (x^d)→(∀ n,w n≠0→∀ p∈n.primeFactors,2<p∧(p:ℝ)<z)→ (∀ u v:ℝ,1≤u→1≤v→u*v=x^d→∃ f g,B f u∧B g v∧w=f*g)→ |∑ q∈Q (x^a) (x^b),∑ n∈Icc 1 ⌊x^d⌋₊,w n*((∑ p∈P,if (p+2)%(q*n)=0 then (1:ℝ) else 0)-P.card/((q*n).totient:ℝ))|≤r*Z x)→let s:=10*d; ∀ c>(exp (-γ)*(U ⌈s⌉₊ false s/s)*L (b/a)),∀ᶠ x in T,let z:=x^(1/10:ℝ);let D:=(O z).prod id;let P:=Q x (2*x); (∑ q∈Q (x^a) (x^b),∑ p∈P.filter (fun p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤ 20*J*c*(Z x)

def H3 : Prop :=
  let γ:=eulerMascheroniConstant;let L:=log;let T:Filter ℝ:=atTop;let Z(x:ℝ):=x/(L x)^2;let Q(a b:ℝ):=(Ioc ⌊a⌋₊ ⌊b⌋₊).filter Prime;let O(z:ℝ):=(range (⌊z⌋₊+1)).filter (fun p=>Prime p∧2<p∧↑p<z);let A(b:Bool):ℝ:=if b then 0 else 2*exp γ;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1));let J:=(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1);((Tendsto (fun x:ℝ=>(primeCounting ⌊x⌋₊:ℝ)*L x/x) T (𝓝 1))∧(∃ M K:ℝ,∀ n≥2,|(∑ p∈(range (n+1)).filter Prime,1/(p:ℝ))-(L (L n)+M)|≤K/L n)∧(0<J)∧(∀ a b:ℝ,0<a→a<b→Tendsto (fun x:ℝ=>∑ q∈Q (x^a) (x^b),1/(q.totient:ℝ)) T (𝓝 (L (b/a))))∧(Tendsto (fun z:ℝ=>(∏ p∈O z,(1-1/((p:ℝ)-1)))*L z) T (𝓝 (2*(exp (-γ)*J)))))→(let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s;(∀ b s,1≤ s→0≤G b s)∧∃ C>0,∀ S:BoundingSieve,let P:=S.prodPrimes.primeFactors;∀ K≥2,(∀ x y:ℝ,2≤x→x≤y→(∏ p∈P.filter (fun p:ℕ=>x≤p∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤L y/L x*(1+K/L x))→∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P,(p:ℝ)<z)→let t:=L (⌈D⌉₊:ℝ);let s:=t/L z;2≤ s→s^13≤t→exp 1≤t→∀ b:Bool,let V:=∏ p∈P,(1-S.nu p);let E:=exp (sqrt K)*t^(-(1/3:ℝ));|(∑ u∈P.powerset,(if ↑(u.prod id)<D∧(∀ p∈u,let v:=u.filter (p≤·);v.card%2=(if b then 1 else 0)→↑(v.prod id)*(p:ℝ)^2<D) then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E)))→(let B(f:ArithmeticFunction ℝ)(u:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤u;let t:ℝ:=4/7-1/50000;let e:ℝ:=1/1000000;∀ η r:ℝ,0<η→0<r→∀ᶠ x in T,∀ w,B w (x^t)→(∀ a d:ℝ,1/3-e≤a→a≤1/2+e→0≤d→d≤e→∃ f g,B f (x^(a-d))∧B g (x^(t-a+d+1/2000000000))∧(∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→let P:=Q x (2*x);|∑ d∈(Icc 1 ⌊x^t⌋₊).filter (fun d=>d.Coprime 2),w d*((∑ p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(Z x))→let a:ℝ:=2959/10360;let b:ℝ:=2/7;let s:ℝ:=99993/35000;∀ c>(exp (-γ)*(U ⌈s⌉₊ false s/s)*L (b/a)),∀ᶠ x in T,let z:=x^(1/10:ℝ);let D:=(O z).prod id;let P:=Q x (2*x);(∑ q∈Q (x^a) (x^b),∑ p∈P.filter (fun p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤ 20*J*c*(Z x)

def H4 : Prop :=
  ((Tendsto (fun x:ℝ=>(Nat.primeCounting ⌊x⌋₊:ℝ)*log x/x) atTop (𝓝 1)) ∧
  (∃ M K:ℝ,∀ n:ℕ,2≤n→|(∑ p∈(range (n+1)).filter Nat.Prime,(1:ℝ)/p)-(log (log n)+M)|≤K/log n) ∧
  (0<(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)) ∧
  (∀ a b:ℝ,0<a→a<b→Tendsto (fun x:ℝ=>∑ q∈(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime,1/(q.totient:ℝ)) atTop (𝓝 (log (b/a)))) ∧
  (Tendsto (fun z:ℝ=>(∏ p∈(range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z),(1-1/((p:ℝ)-1)))*log z) atTop (𝓝 (2*(exp (-eulerMascheroniConstant)*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)))))) ∧
  (let L:=log;let Q(a b:ℝ):=(Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime; let O(z:ℝ):=(range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z); let J:=(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1); let V(a b c:ℝ):=(∀ u:ℝ,c<u→∀ᶠ x:ℝ in atTop,let D:=(O (x^(1/10:ℝ))).prod id; (∑ q∈Q (x^a) (x^b),∑ p∈(Q x (2*x)).filter (fun p=>q∣p+2), if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤20*J*u*(x/(L x)^2)); let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant; let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1)); let F(a b d:ℝ):=(let s:=10*d; V a b (exp (-eulerMascheroniConstant)*(U ⌈s⌉₊ false s/s)*L (b/a))); (∀ a b d:ℝ,1/10≤a→a<b→1/5<d→(1/9≤b∧b≤2/7∧1/2≤b+d∧b≤d∧2*(b+d)-b≤1-2/50000∧2*(b+d)+3*b≤2-2/50000∧23*(b+d)+8*b≤16-23/50000∧23*(b+d)+16*b≤18-23/50000)→F a b d)→ F (2959/10360) (2/7) (99993/350000)→V (1/9) (2/7) (547307774460/1000000000000))

section
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1.H2 := by
  intro ordinary sieve last assembly ros distribution
  obtain ⟨data,join⟩ := assembly
  have he : (2:ℝ)*(1/2000000/10/100)/2 = 1/2000000000 := by norm_num
  have hf : (10:ℝ)*(99993/350000) = 99993/35000 := by norm_num
  have initial := full_inner distribution
  have hlast := last data ros (fun η r hη hr => by
    simpa only [he] using initial η hη r hr)
  exact join (fun a b d ha hab hd shape => sieve data ros a b d ha hab hd
    (ordinary distribution a b d ha hab shape)) (by simpa only [hf] using hlast)

end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1_H2_R2
