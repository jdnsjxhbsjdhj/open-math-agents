import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4
import Mathlib

/-! Use the same prime distribution bound on the original dyadic interval for both
the lower count and the upper bound on occurrences up to the cube root. -/
open Filter Finset Real
open scoped Classical BigOperators Topology Interval

open scoped Classical
open InversePhase renaming rowCost → ρ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1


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

set_option maxHeartbeats 3500000 in
private theorem delay_on_support (h : let P(S:BoundingSieve):=S.prodPrimes.primeFactors
   let V S s:=∏ p∈(P S).filter (fun p:ℕ=>(p:ℝ)<s), (1-S.nu p)
   let dim S K:=∀ x y:ℝ,2≤x→x≤y→
     (∏ p∈(P S).filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x)
   let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant
   let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
   let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
   let R(b:Bool) S D:=∑ t∈(P S).powerset,
     (if ((t.prod id:ℕ):ℝ)<D∧(∀ p∈t,let U:=t.filter (p≤·);
         U.card%2=(if b then 1 else 0)→((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
       then (-1:ℝ)^t.card else 0)*∏ p∈t,S.nu p
   (∀ b s,1≤ s→0≤G b s)∧
   ∃ C>0,∀ S K,2≤K→dim S K→∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P S,(p:ℝ)<z)→
     let t:=log (⌈D⌉₊:ℝ)
     let s:=t/log z
     2≤ s→s^13≤t→exp 1≤t→∀ b,
     let E:=exp (sqrt K)*t^(-(1/3:ℝ))
     |R b S D-V S z|≤V S z*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E))) :
    (let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant
   let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
   let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
   (∀ b s,1≤ s→0≤G b s)∧∃ C>0,∀ S:BoundingSieve,
   let P:=S.prodPrimes.primeFactors
   ∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→
    (∏ p∈P.filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→
   ∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P,(p:ℝ)<z)→
   let t:=log (⌈D⌉₊:ℝ)
   let s:=t/log z
   2≤ s→s^13≤t→exp 1≤t→∀ b:Bool,
   let V:=∏ p∈P,(1-S.nu p)
   let E:=exp (sqrt K)*t^(-(1/3:ℝ))
   |(∑ u∈P.powerset,
    (if ((u.prod id:ℕ):ℝ)<D∧(∀ p∈u,let v:=u.filter (p≤·);
     v.card%2=(if b then 1 else 0)→((v.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
     then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E))) := by
  obtain ⟨hpos,C,hC,he⟩ := h
  refine ⟨hpos,C,hC,?_⟩
  dsimp only at he ⊢
  intro S K hk hd D z hD hz hdz hP hs hr hx b
  have ht := he S K hk hd D z hD hz hdz hP hs hr hx b
  rw [Finset.filter_eq_self.mpr hP] at ht
  exact ht

def H1 : Prop :=
  (Tendsto (fun x:ℝ=>(Nat.primeCounting ⌊x⌋₊:ℝ)*log x/x) atTop (𝓝 1)) ∧
  (let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant
   let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
   let u:ℝ:=50/9
   112249/200000<exp (-eulerMascheroniConstant)*(U ⌈u⌉₊ true u/u)) ∧
  (∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→
    let P:=(Ioc 0 n).filter Nat.Prime
    |(∑ p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
    ∃ E:ℝ,|E|≤K/log n∧(∏ p∈P,(1-(1:ℝ)/p))=exp (-eulerMascheroniConstant)*exp E/log n)

def H2 : Prop :=
  (let L:ℕ→ℝ→ℝ:=Nat.rec (fun _=>0) (fun n f s=>
  let y:ℝ:=2+((n+1:ℕ):ℝ)
  if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ t in
  min (max s (2+(((n+1)%2:ℕ):ℝ))) y..y,f (t-1))
  ∃ C>0,∀ S:BoundingSieve,
  let P:=S.prodPrimes.primeFactors
  ∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→
  (∏ p∈P.filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→
  ∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P,(p:ℝ)<z)→
  let u:=log (⌈D⌉₊:ℝ)
  let s:=u/log z
  2≤ s→s^13≤u→exp 1≤u→∀ b:Bool,
  let V:=∏ p∈P,(1-S.nu p)
  let N:=2*P.card+(if b then 1 else 2)
  let E:=exp (sqrt K)*u^(-(1/3:ℝ))
  |(∑ t∈P.powerset,(if ((t.prod id:ℕ):ℝ)<D∧(∀ p∈t,let U:=t.filter (p≤·);
   U.card%2=(if b then 1 else 0)→((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
    then (-1:ℝ)^t.card else 0)*∏ p∈t,S.nu p)-V|≤
  V*min ((∑ i∈Icc 1 N,if i%2=N%2 then L i s else 0)+C*exp (-s)*E) (C*exp (-s)*(1+E))) →
  let P(S:BoundingSieve):=S.prodPrimes.primeFactors
   let V S s:=∏ p∈(P S).filter (fun p:ℕ=>(p:ℝ)<s), (1-S.nu p)
   let dim S K:=∀ x y:ℝ,2≤x→x≤y→
     (∏ p∈(P S).filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x)
   let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant
   let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
   let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
   let R(b:Bool) S D:=∑ t∈(P S).powerset,
     (if ((t.prod id:ℕ):ℝ)<D∧(∀ p∈t,let U:=t.filter (p≤·);
         U.card%2=(if b then 1 else 0)→((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
       then (-1:ℝ)^t.card else 0)*∏ p∈t,S.nu p
   (∀ b s,1≤ s→0≤G b s)∧
   ∃ C>0,∀ S K,2≤K→dim S K→∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P S,(p:ℝ)<z)→
     let t:=log (⌈D⌉₊:ℝ)
     let s:=t/log z
     2≤ s→s^13≤t→exp 1≤t→∀ b,
     let E:=exp (sqrt K)*t^(-(1/3:ℝ))
     |R b S D-V S z|≤V S z*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E))

def H3 : Prop :=
  let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant
   let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
   (Tendsto (fun x:ℝ=>(Nat.primeCounting ⌊x⌋₊:ℝ)*log x/x) atTop (𝓝 1))→
   let u:ℝ:=50/9
   112249/200000<exp (-eulerMascheroniConstant)*(U ⌈u⌉₊ true u/u)→
   (let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
   (∀ b s,1≤ s→0≤G b s)∧∃ C>0,∀ S:BoundingSieve,
   let P:=S.prodPrimes.primeFactors
   ∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→
    (∏ p∈P.filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→
   ∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P,(p:ℝ)<z)→
   let t:=log (⌈D⌉₊:ℝ)
   let s:=t/log z
   2≤ s→s^13≤t→exp 1≤t→∀ b:Bool,
   let V:=∏ p∈P.filter (fun p:ℕ=>(p:ℝ)<z),(1-S.nu p)
   let E:=exp (sqrt K)*t^(-(1/3:ℝ))
   |(∑ u∈P.powerset,
    (if ((u.prod id:ℕ):ℝ)<D∧(∀ p∈u,let v:=u.filter (p≤·);
     v.card%2=(if b then 1 else 0)→((v.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
     then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E)))→
   (∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→
    let P:=(Ioc 0 n).filter Nat.Prime
    |(∑ p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
    ∃ E:ℝ,|E|≤K/log n∧(∏ p∈P,(1-(1:ℝ)/p))=exp (-eulerMascheroniConstant)*exp E/log n)→
   (let B(f:ArithmeticFunction ℝ)(u:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤u
   let t:ℝ:=4/7-1/50000
   let e:ℝ:=1/1000000
   ∀ η>(0:ℝ),∀ r>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ w,B w (x^t)→
   (∀ a d:ℝ,1/3-e≤a→a≤1/2+e→0≤d→d≤e→
    ∃ f g,B f (x^(a-d))∧B g (x^(t-a+d+2*(1/2000000/10/100)/2))∧
      (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→
   let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
   |∑ d∈(Icc 1 ⌊x^t⌋₊).filter (fun d=>d.Coprime 2),
    w d*((∑ p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(x/(log x)^2))→
   let C:=∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1
  ∀ᶠ x:ℝ in atTop,
    20*C*(561245/1000000)*(x/(log x)^2)≤
      ∑ p∈Ioc ⌊x⌋₊ ⌊2*x⌋₊,if 32≤p∧p.Prime∧∀ q∈(p+2).primeFactorsList,p<q^10 then (1:ℝ) else 0

def H4 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (λ b _=>A b) (λ _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1));let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
 (∀b s,1≤ s→0≤G b s)∧∃C>0,∀S:BoundingSieve,let P:=S.prodPrimes.primeFactors
 ∀K:ℝ,2≤K→(∀x y:ℝ,2≤x→x≤y→(∏p∈P.filter (λ p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→∀D z:ℝ,1<D→1<z→z≤D→(∀p∈P,(p:ℝ)<z)→let t:=log (⌈D⌉₊:ℝ);let s:=t/log z
 2≤ s→s^13≤t→exp 1≤t→∀b:Bool,let V:=∏p∈P,(1-S.nu p);let E:=exp (√K)*t^(-(1/3:ℝ))
 |(∑u∈P.powerset,(if ↑(u.prod id)<D∧(∀p∈u,let v:=u.filter (p≤·);
 v.card%2=(if b then 1 else 0)→↑(v.prod id)*(p:ℝ)^2<D)
 then (-1:ℝ)^u.card else 0)*∏p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E)))→(∀t<(1/2:ℝ),∀A≥(1:ℝ),∃c>(0:ℝ),∀x≥(3:ℝ),(∑q∈Icc 1 ⌊x^t⌋₊,⨆a:(ZMod q)ˣ,|({p:ℕ|p.Prime∧(p:ZMod q)=a∧p≤x}.ncard:ℝ)-(Nat.primeCounting ⌊x⌋₊:ℝ)/q.totient|)≤c*x/(log x)^A)→(let A:=ArithmeticFunction ℝ;let B(w:A):=∀n,|w n|≤1;let e:ℝ:=1/1000000
 ∀t:ℝ,t≤8/13→∀η>(0:ℝ),∀r>(0:ℝ),∀ᶠ x:ℝ in atTop,let V(f:A)(a:ℝ):=B f∧∀n,f n≠0→(n:ℝ)≤x^a
 ∀w:A,B w→(t=499999/1000000∨(t=4/7-1/50000∧V w t∧∀a d:ℝ,1/3-e≤a→a≤1/2+e→0≤d→d≤e→∃f g,V f (a-d)∧V g (t-a+d+1/2000000000)∧(∀n,g n≠0→∀p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)∨
 (1/2≤t∧∀a d:ℝ,0<d→d≤e→d≤a→a≤1/3+e→∃m:ℝ,let l:=a-d;let v:=t-m-l;let u:=t+d
 1/9≤ m∧m≤2/7∧0≤v∧t-m≤4/9∧2*u-m≤1-1/30000∧2*u+3*m≤2-1/30000∧23*u+8*m≤16-1/2500∧23*u+16*m≤18-1/2500∧∃f g h,V f l∧V g m∧V h v∧w=f*g*h))→let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
 |∑d∈(Icc 1 ⌊x^t⌋₊).filter (λ d=>d.Coprime 2),w d*((∑p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(x/(log x)^2))→∀ᶠ x:ℝ in atTop,let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter λ p=>32≤p∧p.Prime∧∀q∈(p+2).primeFactorsList,p<q^10;let V:ℝ:=(∏' p:ℕ,if p.Prime∧2<p then 1-1/((p:ℝ)-1)^2 else 1)*x/(50000*(log x)^2)
 (∑p∈P,((((p+2).primeFactorsList.filter λ q=>decide (q^5≤p^2)).filter λ q=>decide (q^3≤p)).length:ℝ))≤722773*V

section
set_option maxHeartbeats 5500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4.H3 := by
  intro data convert lower upper hRows
  specialize upper hRows
  intro sieve prime dist
  have h := convert sieve
  have hl := lower data.1 data.2.1 h data.2.2 (full_inner dist)
  have hu := upper (delay_on_support h) prime dist
  filter_upwards [hl,hu] with x hx hu
  dsimp only at hx hu ⊢
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at hx
  refine ⟨?_,hu⟩
  exact le_trans (le_of_eq (by ring)) hx
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1
