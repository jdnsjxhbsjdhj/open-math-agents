import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1
import Mathlib
open Finset Filter Real
open _root_.Nat renaming Prime → P
open _root_.Nat renaming totient → φ
open ArithmeticFunction (vonMangoldt)
open scoped Classical Topology BigOperators Interval

open scoped Classical
open InversePhase renaming rowCost → ρ, taylorCost → σ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)+Nat.find (σ e b)≤N)→
  (Tendsto (fun n:ℕ=>(∏ p∈(range (n+1)).filter Nat.Prime,(1-(1:ℝ)/p))*log n) atTop (𝓝 (exp (-Real.eulerMascheroniConstant))))→(∃ a>(0:ℝ),∀ A>(0:ℝ),∃ C>(0:ℝ),∀ {d:ℕ} [NeZero d] (χ:DirichletCharacter ℂ d),χ≠1→∀ {y:ℕ},2≤y→(d:ℝ)≤(log y)^A→‖∑ n∈Icc 1 y,(vonMangoldt n:ℂ)*χ (n:ZMod d)‖≤C*((y:ℝ)*exp (-(a*sqrt (log y))))) →
  let c:ℝ:=1/2000000000
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→
  ∀ η:ℝ,0<η→∃ C:ℝ,0≤C∧∀ᶠ x:ℝ in atTop,
  let l:=(2-4*a)/3-1/1000000
  let V(f:ArithmeticFunction ℝ)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q
  ∀ w:ArithmeticFunction ℝ,V w (x^l)→(∃ Q:Finset ℕ,2∉Q∧∀ n,w n≠0→n.primeFactors⊆Q)→
  (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^l→∃ f g,V f Q∧V g R∧w=f*g)→
  (∀ u:ℝ,0≤u→u≤l→∃ f g,V f (x^(u+c))∧V g (x^(l-u))∧
  (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→
  let Q:=(Icc 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>
    let r:ℝ:=q
    P q∧x<r^3∧r^5≤(2*x)^2∧2*x<r^3∧r^5≤x^2∧a<log r/log x∧log r/log x≤b
  ∀ j∈range (Nat.log 2 (⌊2*x+2⌋₊-1)+1),
  ∀ y∈Set.Icc x (2*x),let z:=x^(1/log (log x));
  let M:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id
  |∑ k∈(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime M),vonMangoldt k*
  (∑ q∈Q.filter (fun q=>Nat.log 2 (q-1)=j),if q^5≤k^2∧k<q^3 then
  ∑ d∈(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2),
  w d*((if q*d∣k+2 then (1:ℝ) else 0)-(if k.Coprime (q*d) then ((q*d).totient:ℝ)⁻¹ else 0))
  else 0)|≤C*x/(log x)^3

def H2 : Prop :=
  ∃ D:ℝ,0≤D∧∀ᶠ x:ℝ in atTop,
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→
  let l:=(2-4*a)/3-1/1000000
  let I:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter P
  let Q:=(Icc 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>
    let r:ℝ:=q
    P q∧x<r^3∧r^5≤(2*x)^2∧2*x<r^3∧r^5≤x^2∧a<log r/log x∧log r/log x≤b
  ∀ w:ArithmeticFunction ℝ,(∀ n,|w n|≤1)→(∃ Q:Finset ℕ,2∉Q∧∀ n,w n≠0→n.primeFactors⊆Q)→
  ∀ j:ℕ,∀ E:ℝ,0≤E→
  (∀ y∈Set.Icc x (2*x),let z:=x^(1/log (log x));
  let M:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id
  |∑ k∈(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime M),vonMangoldt k*
  (∑ q∈Q.filter (fun q=>Nat.log 2 (q-1)=j),if q^5≤k^2∧k<q^3 then
  ∑ d∈(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2),
  w d*((if q*d∣k+2 then (1:ℝ) else 0)-(if k.Coprime (q*d) then ((q*d).totient:ℝ)⁻¹ else 0))
  else 0)|≤E)→
  |∑ q∈Q.filter (fun q=>Nat.log 2 (q-1)=j),∑ n∈Icc 1 ⌊x^l⌋₊,w n*((∑ p∈I,if (p+2)%(q*n)=0 then (1:ℝ) else 0)-I.card/(φ (q*n):ℝ))|≤(E+D*(⌊2*x⌋₊:ℝ)^(3/4:ℝ))/log (⌊x⌋₊:ℝ)

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1.H1 := by
  classical
  intro pre lift hJoint
  specialize pre hJoint
  intro hm hs
  dsimp only
  intro a b ha hab he hn η hη
  obtain ⟨C,hC,hp⟩ := pre hm hs a b ha hab he hn η hη
  obtain ⟨D,hD,hf⟩ := lift
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [hp,hf,eventually_gt_atTop (1:ℝ)] with x hp hf hx
  dsimp only at hp hf ⊢
  intro w hw hodd hsplit hrough j hj
  have hl := Real.log_pos hx
  have xx : 0≤x := (zero_lt_one.trans hx).le
  have hE : 0≤C*x/(log x)^3 := div_nonneg (mul_nonneg hC xx) (pow_nonneg hl.le _)
  exact hf a b ha hab he hn w hw.1 hodd j (C*x/(log x)^3) hE
    (hp w hw hodd hsplit hrough j hj)

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1
