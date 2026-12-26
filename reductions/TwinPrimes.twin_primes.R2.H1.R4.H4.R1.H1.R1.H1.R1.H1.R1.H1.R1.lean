import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-! The long free factor and the other Heath–Brown pieces of the first-prime prefix. -/
open _root_.Nat renaming log → nl
open List renaming replicate → rp
open List (cons)
open Finset renaming range → rg
open ArithmeticFunction renaming log → al
open ArithmeticFunction (vonMangoldt)
open Set renaming Icc → Jx
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius
open scoped Classical
open InversePhase renaming rowCost → ρ, taylorCost → σ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→
  ∃ C>0,∀ᶠ x:ℝ in atTop,
  let l:=(2-4*a)/3-1/1000000
  let S:=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)
  ∀ w:ArithmeticFunction ℝ,(∀ n,|w n|≤1)→
  ∀ j:ℕ,∀ y∈Set.Icc x (2*x),let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let K(k:ℕ):=∑ q∈S.filter (fun q=>Nat.log 2 (q-1)=j),if q^5≤k^2∧k<q^3 then
  ∑ d∈(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2),
  w d*((if q*d∣k+2 then (1:ℝ) else 0)-(if k.Coprime (q*d) then ((q*d).totient:ℝ)⁻¹ else 0))
  else 0;
  let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (List.cons p.1)));
  let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50);
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let B(k:ℕ):=∑ o:Fin 6,∑ L∈(T (2*(o.val+1)) k).filter (fun L=>
  let U:=range L.length;let b':=⌊(k:ℝ)^(1-a')⌋₊;
  ¬(U.powerset.filter (fun I=>⌈(k:ℝ)^a'⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤b')).Nonempty∧
  ∃ i∈U,b'<L[i]!),
  (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]).zipWith
  (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod;
  |∑ k∈(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime P),B k*K k|≤C*x/(log x)^3

def H2 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)+Nat.find (σ e b)≤N)→
  (∃a>(0:ℝ),∀A>(0:ℝ),∃C>(0:ℝ),∀{d:ℕ} [NeZero d] (χ:DirichletCharacter ℂ d),χ≠1→∀{y:ℕ},2≤y→(d:ℝ)≤(log y)^A→‖∑n∈Icc 1 y,(vonMangoldt n:ℂ)*χ (n:ZMod d)‖≤C*((y:ℝ)*exp (-(a*sqrt (log y)))))→
  let c:ℝ:=1/2000000000
  ∀a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→
  ∀η:ℝ,0<η→∃C>0,∀ᶠ x:ℝ in atTop,
  let l:=(2-4*a)/3-1/1000000
  let S:=(Icc 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>let r:ℝ:=q;q.Prime∧x<r^3∧r^5≤(2*x)^2∧2*x<r^3∧r^5≤x^2∧a<log r/log x∧log r/log x≤b
  let V(f:ArithmeticFunction ℝ)(Q:ℝ):=(∀n,|f n|≤1)∧∀n,f n≠0→(n:ℝ)≤Q
  ∀w:ArithmeticFunction ℝ,V w (x^l)→(∃Q:Finset ℕ,2∉Q∧∀n,w n≠0→n.primeFactors⊆Q)→
  (∀Q R:ℝ,1≤Q→1≤R→Q*R=x^l→∃f g,V f Q∧V g R∧w=f*g)→
  (∀u:ℝ,0≤u→u≤l→∃f g,V f (x^(u+c))∧V g (x^(l-u))∧
  (∀n,g n≠0→∀p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→
  ∀j≤nl 2 (⌊2*x+2⌋₊-1),∀y∈Jx x (2*x),let z:=x^(1/log (log x));
  let P:=((rg (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let K(k:ℕ):=∑q∈S.filter (fun q=>nl 2 (q-1)=j),if q^5≤k^2∧k<q^3 then
  ∑d∈(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2),
  w d*((if q*d∣k+2 then (1:ℝ) else 0)-(if k.Coprime (q*d) then ((q*d).totient:ℝ)⁻¹ else 0))
  else 0;
  let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (cons p.1)));
  let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50);
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let B(k:ℕ):=∑o:Fin 6,∑L∈(T (2*(o.1+1)) k).filter (fun L=>
  let U:=rg L.length;let b':=⌊(k:ℝ)^(1-a')⌋₊;
  ¬(U.powerset.filter (fun I=>⌈(k:ℝ)^a'⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤b')).Nonempty∧
  ∃i∈U,b'<L[i]!),
  (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((rp (o.1+1) G++rp o.1 (ζ:ArithmeticFunction ℝ)++[al]).zipWith
  (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod;
  |∑k∈(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime P),(vonMangoldt k-B k)*K k|≤C*x/(log x)^3

section
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hI hR hJoint
  specialize hR hJoint
  intro _hmertens hsw
  dsimp only
  intro a b ha hab he hn η hη
  obtain ⟨C,hC,hI⟩ := hI a b ha hab he hn
  obtain ⟨D,hD,hR⟩ := hR hsw a b ha hab he hn η hη
  refine ⟨C+D,(add_pos hC hD).le,?_⟩
  filter_upwards [hI,hR] with x hxI hxR
  try dsimp only
  intro w hw ho hs hr j hj y hy
  have hjq : j≤Nat.log 2 (⌊2*x+2⌋₊-1) := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hI := hxI w hw.1 j y hy
  have hR := hxR w hw ho hs hr j hjq y hy
  simp only [sub_mul,sum_sub_distrib] at hR
  rw [add_mul,add_div]
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [(abs_le.mp hI).1,(abs_le.mp hR).1]
  · linarith only [(abs_le.mp hI).2,(abs_le.mp hR).2]
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
