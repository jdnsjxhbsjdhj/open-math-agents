import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Common individual-modulus prime-interval input before the two analytic siblings. -/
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
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2

def H1 : Prop :=
  (∃ a>(0:ℝ),∀ A>(0:ℝ),∃ C>(0:ℝ),∀ {d:ℕ} [NeZero d] (χ:DirichletCharacter ℂ d),χ≠1→∀ {y:ℕ},2≤y→(d:ℝ)≤(log y)^A→‖∑ n∈Icc 1 y,(vonMangoldt n:ℂ)*χ (n:ZMod d)‖≤C*((y:ℝ)*exp (-(a*sqrt (log y))))) →
  ∃ t>(0:ℝ),∀ A>(0:ℝ),∃ C>(0:ℝ),∀ (q:ℕ) [NeZero q] (r:(ZMod q)ˣ) {y:ℕ},2≤y→(q:ℝ)≤(log y)^A→let L(n:ℕ):ℂ:=vonMangoldt n; ‖(q.totient:ℂ)*(∑ n∈Icc 1 y,if (r:ZMod q)=(n:ZMod q) then L n else 0)-(∑ n∈Icc 1 y,L n*(if n.Coprime q then 1 else 0))‖≤(q.totient:ℝ)*(C*((y:ℝ)*exp (-(t*sqrt (log y)))))

def H2 : Prop :=
  (∃ t>(0:ℝ),∀ A>(0:ℝ),∃ C>(0:ℝ),∀ (q:ℕ) [NeZero q] (r:(ZMod q)ˣ) {y:ℕ},2≤y→(q:ℝ)≤(log y)^A→let L(n:ℕ):ℂ:=vonMangoldt n; ‖(q.totient:ℂ)*(∑ n∈Icc 1 y,if (r:ZMod q)=(n:ZMod q) then L n else 0)-(∑ n∈Icc 1 y,L n*(if n.Coprime q then 1 else 0))‖≤(q.totient:ℝ)*(C*((y:ℝ)*exp (-(t*sqrt (log y)))))) →
  ∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A

def H3 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)+Nat.find (σ e b)≤N)→
  (∀A≥(1:ℝ),∃C>0,∀ᶠ x:ℝ in atTop,∀u v:ℝ,x≤u→u≤v→v≤2*x→∀q r:ℕ,0<q → r.Coprime q→|∑p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A)→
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
theorem main : H1 → H2 → H3 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro chars unweight physical hJoint
  specialize physical hJoint
  intro hsw
  exact physical (unweight (chars hsw))
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
