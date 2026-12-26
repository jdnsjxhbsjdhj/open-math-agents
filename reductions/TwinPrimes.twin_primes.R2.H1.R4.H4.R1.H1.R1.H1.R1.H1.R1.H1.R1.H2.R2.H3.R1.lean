import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
import Mathlib
/-! The balanced and three-long parts of the first-mark prefix. -/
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
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1

private theorem split_factors {ι : Type} (J : Finset ι) (v : ι → ℝ) (p q : ι → Prop)
    [DecidablePred p] [DecidablePred q] :
    (∑ i∈J,v i)-(∑ i∈J.filter (fun i=>¬p i∧q i),v i) =
      (∑ i∈J.filter p,v i)+(∑ i∈J.filter (fun i=>¬p i∧¬q i),v i) := by
  simp only [sum_filter,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hp : p i <;> by_cases hq : q i <;> simp [hp,hq]

section

def H1 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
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
 let Q(k:ℕ)(L:List ℕ):=(rg L.length).powerset.filter (fun I=>
 ⌈(k:ℝ)^a'⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤⌊(k:ℝ)^(1-a')⌋₊);
 let U(k:ℕ)(L:List ℕ):=∃i∈rg L.length,⌊(k:ℝ)^(1-a')⌋₊<L[i]!;
 let B(k:ℕ):=∑o:Fin 6,∑L∈(T (2*(o.1+1)) k).filter (fun L=>(Q k L).Nonempty),
 (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((rp (o.1+1) G++rp o.1 (ζ:ArithmeticFunction ℝ)++[al]).zipWith
 (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod;
 |∑k∈(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime P),B k*K k|≤C*x/(log x)^3

def H2 : Prop :=
  (∀e>(0:ℝ),∃N,∀b,Nat.find (σ e b)≤N)→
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
 let Q(k:ℕ)(L:List ℕ):=(rg L.length).powerset.filter (fun I=>
 ⌈(k:ℝ)^a'⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤⌊(k:ℝ)^(1-a')⌋₊);
 let U(k:ℕ)(L:List ℕ):=∃i∈rg L.length,⌊(k:ℝ)^(1-a')⌋₊<L[i]!;
 let B(k:ℕ):=∑o:Fin 6,∑L∈(T (2*(o.1+1)) k).filter (fun L=>¬(Q k L).Nonempty∧¬U k L),
 (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((rp (o.1+1) G++rp o.1 (ζ:ArithmeticFunction ℝ)++[al]).zipWith
 (fun(g:ArithmeticFunction ℝ) p=>g p) L).prod;
 |∑k∈(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime P),B k*K k|≤C*x/(log x)^3

def H3 : Prop :=
  ∀ (x:ℝ),0≤x→∀ k:ℕ,(k:ℝ)≤2*x→
  let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (List.cons p.1)));
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  ArithmeticFunction.vonMangoldt k=∑ o:Fin 6,∑ L∈T (2*(o.val+1)) k,
  (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]).zipWith
  (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.H3 := by
  intro hII hIII hHB hJoint
  specialize hII (InversePhase.row_part hJoint)
  specialize hIII (InversePhase.taylor_part hJoint)
  intro hinterval
  dsimp only
  intro a b ha hab he hn η hη
  obtain ⟨C,hC,hII⟩ := hII hinterval a b ha hab he hn η hη
  obtain ⟨D,hD,hIII⟩ := hIII hinterval a b ha hab he hn η hη
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [hII,hIII,eventually_ge_atTop (0:ℝ)] with x hII hIII hx
  try dsimp only
  intro w hw ho hs hr j hj y hy
  have hII := hII w hw ho hs hr j hj y hy
  have hIII := hIII w hw ho hs hr j hj y hy
  let l := (2-4*a)/3-1/1000000
  let S := (Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)
  let z:=x^(1/log (log x))
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id
  let K(k:ℕ):=∑ q∈S.filter (fun q=>Nat.log 2 (q-1)=j),if q^5≤k^2∧k<q^3 then
    ∑ d∈(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2),
    w d*((if q*d∣k+2 then (1:ℝ) else 0)-(if k.Coprime (q*d) then ((q*d).totient:ℝ)⁻¹ else 0))
    else 0
  let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (List.cons p.1)))
  let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50)
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
  let Q(k:ℕ)(L:List ℕ):=(range L.length).powerset.filter (fun I=>
    ⌈(k:ℝ)^a'⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤⌊(k:ℝ)^(1-a')⌋₊)
  let U(k:ℕ)(L:List ℕ):=∃ i∈range L.length,⌊(k:ℝ)^(1-a')⌋₊<L[i]!
  let B₁(k:ℕ):=∑ o:Fin 6,∑ L∈(T (2*(o.val+1)) k).filter (fun L=>¬(Q k L).Nonempty∧U k L),
    (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]).zipWith
    (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod
  let B₂(k:ℕ):=∑ o:Fin 6,∑ L∈(T (2*(o.val+1)) k).filter (fun L=>(Q k L).Nonempty),
    (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]).zipWith
    (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod
  let B₃(k:ℕ):=∑ o:Fin 6,∑ L∈(T (2*(o.val+1)) k).filter (fun L=>¬(Q k L).Nonempty∧¬U k L),
    (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]).zipWith
    (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod
  let J := (Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime P)
  change |∑ k∈J,(ArithmeticFunction.vonMangoldt k-B₁ k)*K k| ≤ _
  change |∑ k∈J,B₂ k*K k| ≤ _ at hII
  change |∑ k∈J,B₃ k*K k| ≤ _ at hIII
  have hParts : (∑ k∈J,(ArithmeticFunction.vonMangoldt k-B₁ k)*K k) =
      ∑ k∈J,(B₂ k+B₃ k)*K k := by
    refine sum_congr rfl fun k hk => ?_
    apply congrArg (fun v : ℝ => v * K k)
    have hk' := (mem_Ioc.mp (mem_filter.mp hk).1).2
    have hkReal : (k:ℝ) ≤ y := (Nat.le_floor_iff (hx.trans hy.1)).mp hk'
    have hp := hHB x hx k (hkReal.trans hy.2)
    rw [hp]
    dsimp only [B₁,B₂,B₃]
    rw [←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun o _ => split_factors _ _ (fun L => (Q k L).Nonempty) (U k)
  rw [hParts]
  simp only [add_mul,sum_add_distrib]
  exact (abs_add_le _ _).trans ((add_le_add hII hIII).trans_eq (by ring))
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1
