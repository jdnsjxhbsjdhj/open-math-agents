import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1
import Mathlib
open Filter Finset Real
open scoped Classical BigOperators Topology Interval

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1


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

private theorem join_prime_intervals {A B C : ℕ} (ha : A ≤ B) (hb : B ≤ C) :
    ((Ioc A B).filter Nat.Prime) ∪ ((Ioc B C).filter Nat.Prime) = (Ioc A C).filter Nat.Prime := by
  ext q
  simp only [mem_union, mem_filter, mem_Ioc]
  constructor
  · rintro (⟨⟨h₁,h₂⟩,hp⟩ | ⟨⟨h₁,h₂⟩,hp⟩)
    · exact ⟨⟨h₁,h₂.trans hb⟩,hp⟩
    · exact ⟨⟨ha.trans_lt h₁,h₂⟩,hp⟩
  · rintro ⟨⟨h₁,h₂⟩,hp⟩
    rcases le_or_gt q B with h | h
    · exact Or.inl ⟨⟨h₁,h⟩,hp⟩
    · exact Or.inr ⟨⟨h,h₂⟩,hp⟩

private theorem disjoint_prime_intervals (A B C : ℕ) :
    Disjoint ((Ioc A B).filter Nat.Prime) ((Ioc B C).filter Nat.Prime) := by
  refine Finset.disjoint_left.mpr ?_
  intro q h₁ h₂
  exact (mem_Ioc.mp (mem_filter.mp h₂).1).1.not_ge (mem_Ioc.mp (mem_filter.mp h₁).1).2

def H1 : Prop :=
  (let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1));let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
  (∀ b s,1≤ s→0≤G b s)∧∃ C>0,∀ S:BoundingSieve,let P:=S.prodPrimes.primeFactors
  ∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→(∏ p∈P.filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P,(p:ℝ)<z)→let t:=log (⌈D⌉₊:ℝ);let s:=t/log z
  2≤ s→s^13≤t→exp 1≤t→∀ b:Bool,let V:=∏ p∈P,(1-S.nu p);let E:=exp (sqrt K)*t^(-(1/3:ℝ))
  |(∑ u∈P.powerset,(if ↑(u.prod id)<D∧(∀ p∈u,let v:=u.filter (p≤·);
  v.card%2=(if b then 1 else 0)→↑(v.prod id)*(p:ℝ)^2<D)
  then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E)))→(let B(f:ArithmeticFunction ℝ)(u:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤u;let t:ℝ:=4/7-1/50000;let e:ℝ:=1/1000000
  ∀ η>(0:ℝ),∀ r>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ w,B w (x^t)→(∀ a d:ℝ,1/3-e≤a→a≤1/2+e→0≤d→d≤e→∃ f g,B f (x^(a-d))∧B g (x^(t-a+d+2*(1/2000000/10/100)/2))∧(∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  |∑ d∈(Icc 1 ⌊x^t⌋₊).filter (fun d=>d.Coprime 2),w d*((∑ p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(x/(log x)^2))→∀ c>(59542154461/1000000000000:ℝ),∀ᶠ x:ℝ in atTop,let z:=x^(1/10:ℝ);let D:ℕ:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z)).prod id;let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  (∑ q∈(Ioc ⌊x^(1/10:ℝ)⌋₊ ⌊x^(1/9:ℝ)⌋₊).filter Nat.Prime,∑ p∈P.filter (fun p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤
  20*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*c*(x/(log x)^2)

def H2 : Prop :=
  (let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1));let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
  (∀ b s,1≤ s→0≤G b s)∧∃ C>0,∀ S:BoundingSieve,let P:=S.prodPrimes.primeFactors
  ∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→(∏ p∈P.filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P,(p:ℝ)<z)→let t:=log (⌈D⌉₊:ℝ);let s:=t/log z
  2≤ s→s^13≤t→exp 1≤t→∀ b:Bool,let V:=∏ p∈P,(1-S.nu p);let E:=exp (sqrt K)*t^(-(1/3:ℝ))
  |(∑ u∈P.powerset,(if ↑(u.prod id)<D∧(∀ p∈u,let v:=u.filter (p≤·);
  v.card%2=(if b then 1 else 0)→↑(v.prod id)*(p:ℝ)^2<D)
  then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E)))→(let A:=ArithmeticFunction ℝ;let B(w:A):=∀ n,|w n|≤1;let e:ℝ:=1/1000000
  ∀ t:ℝ,t≤8/13→∀ η>(0:ℝ),∀ r>(0:ℝ),∀ᶠ x:ℝ in atTop,let V(f:A)(a:ℝ):=B f∧∀ n,f n≠0→(n:ℝ)≤x^a
  ∀ w:A,B w→(t=499999/1000000∨(t=4/7-1/50000∧V w t∧∀ a d:ℝ,1/3-e≤a→a≤1/2+e→0≤d→d≤e→∃ f g,V f (a-d)∧V g (t-a+d+1/2000000000)∧(∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)∨
  (1/2≤t∧∀ a d:ℝ,0<d→d≤e→d≤a→a≤1/3+e→∃ m:ℝ,let l:=a-d;let v:=t-m-l;let u:=t+d
  1/9≤ m∧m≤2/7∧0≤v∧t-m≤4/9∧2*u-m≤1-1/30000∧2*u+3*m≤2-1/30000∧23*u+8*m≤16-1/2500∧23*u+16*m≤18-1/2500∧∃ f g h,V f l∧V g m∧V h v∧w=f*g*h))→let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  |∑ d∈(Icc 1 ⌊x^t⌋₊).filter (fun d=>d.Coprime 2),w d*((∑ p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(x/(log x)^2))→∀ c>(547307774460/1000000000000:ℝ),∀ᶠ x:ℝ in atTop,let z:=x^(1/10:ℝ);let D:ℕ:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z)).prod id;let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  (∑ q∈(Ioc ⌊x^(1/9:ℝ)⌋₊ ⌊x^(2/7:ℝ)⌋₊).filter Nat.Prime,∑ p∈P.filter (fun p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤
  20*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*c*(x/(log x)^2)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1.H1 := by
  intro first later ros discrepancy c hc
  let u : ℝ := 59542154461/1000000000000
  let v : ℝ := 547307774460/1000000000000
  let e := (c-u-v)/2
  have huv : u+v ≤ 6068629/10000000 := by norm_num [u,v]
  have he : 0 < e := by dsimp only [e]; linarith only [huv,hc]
  filter_upwards [first ros (full_inner discrepancy) (u+e) (lt_add_of_pos_right _ he),
    later ros discrepancy (v+e) (lt_add_of_pos_right _ he),
    eventually_ge_atTop (1:ℝ)] with x hfirst hlater hx
  have ha := Nat.floor_mono (rpow_le_rpow_of_exponent_le hx (by norm_num : (1/10:ℝ) ≤ 1/9))
  have hb := Nat.floor_mono (rpow_le_rpow_of_exponent_le hx (by norm_num : (1/9:ℝ) ≤ 2/7))
  dsimp only at hfirst hlater ⊢
  rw [← join_prime_intervals ha hb, Finset.sum_union (disjoint_prime_intervals ..)]
  exact (add_le_add hfirst hlater).trans_eq (by dsimp only [e]; ring)

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1
