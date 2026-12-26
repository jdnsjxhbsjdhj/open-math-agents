import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1
import Mathlib
/- Expose the delay envelope to both physical interior and endpoint estimates. -/
open Real renaming eulerMascheroniConstant → γ
open _root_.Nat renaming Prime → P
open _root_.Nat renaming Coprime → O
open _root_.Nat renaming primeFactors → pf
open _root_.Nat renaming totient → φ
open Filter Finset Real
open scoped Classical BigOperators Topology Interval
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H3_R1

def H1 : Prop :=
 (∀ η ε:ℝ,0<η→0<ε→∀ᶠ x:ℝ in atTop,∀ a b:ℝ,η≤a→a≤b→
 |(∑ p∈(Ico ⌈x^a⌉₊ ⌈x^b⌉₊).filter (fun p=>p.Prime∧2<p),1/(p:ℝ))-log (b/a)|≤ε) ∧
 ((66015/100000:ℝ)≤(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1))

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

section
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

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1.H3 := by
  intro data delay
  exact ⟨data,fun h => delay_on_support (delay h)⟩
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H3_R1
