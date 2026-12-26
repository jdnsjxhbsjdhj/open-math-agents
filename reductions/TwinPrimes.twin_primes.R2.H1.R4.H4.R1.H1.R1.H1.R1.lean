import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1
import Mathlib
open Finset Filter Real
open _root_.Nat renaming Prime → P
open _root_.Nat renaming totient → φ
open ArithmeticFunction (vonMangoldt)
open scoped Classical Topology BigOperators Interval

open scoped Classical
open InversePhase renaming rowCost → ρ, taylorCost → σ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1

def H1 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)+Nat.find (σ e b)≤N)→
  (Tendsto (fun n:ℕ=>(∏ p∈(range (n+1)).filter Nat.Prime,(1-(1:ℝ)/p))*log n) atTop (𝓝 (exp (-Real.eulerMascheroniConstant))))→(∃ a>(0:ℝ),∀ A>(0:ℝ),∃ C>(0:ℝ),∀ {d:ℕ} [NeZero d] (χ:DirichletCharacter ℂ d),χ≠1→∀ {y:ℕ},2≤y→(d:ℝ)≤(log y)^A→‖∑ n∈Icc 1 y,(vonMangoldt n:ℂ)*χ (n:ZMod d)‖≤C*((y:ℝ)*exp (-(a*sqrt (log y))))) →
  let c:ℝ:=1/2000000000
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→
  ∀ η:ℝ,0<η→∃ C D:ℝ,0≤C∧0≤D∧∀ᶠ x:ℝ in atTop,
  let l:=(2-4*a)/3-1/1000000
  let V(f:ArithmeticFunction ℝ)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q
  ∀ w:ArithmeticFunction ℝ,V w (x^l)→(∃ Q:Finset ℕ,2∉Q∧∀ n,w n≠0→n.primeFactors⊆Q)→
  (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^l→∃ f g,V f Q∧V g R∧w=f*g)→
  (∀ u:ℝ,0≤u→u≤l→∃ f g,V f (x^(u+c))∧V g (x^(l-u))∧
  (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→
  let I:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter P
  let Q:=(Icc 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>
    let r:ℝ:=q
    P q∧x<r^3∧r^5≤(2*x)^2∧2*x<r^3∧r^5≤x^2∧a<log r/log x∧log r/log x≤b
  ∀ j∈range (Nat.log 2 (⌊2*x+2⌋₊-1)+1),
  |∑ q∈Q.filter (fun q=>Nat.log 2 (q-1)=j),∑ n∈Icc 1 ⌊x^l⌋₊,w n*((∑ p∈I,if (p+2)%(q*n)=0 then (1:ℝ) else 0)-I.card/(φ (q*n):ℝ))|≤(C*x/(log x)^3+D*(⌊2*x⌋₊:ℝ)^(3/4:ℝ))/log (⌊x⌋₊:ℝ)

def H2 : Prop :=
  ∀ C D ε:ℝ,0≤C→0≤D→0<ε→∀ᶠ x:ℝ in atTop,
  let J:=range (Nat.log 2 (⌊2*x+2⌋₊-1)+1)
  (J.card:ℝ)*((C*x/(log x)^3+D*(⌊2*x⌋₊:ℝ)^(3/4:ℝ))/log (⌊x⌋₊:ℝ))≤ε*(x/(log x)^2)

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1.H1 := by
  classical
  intro cells cost hJoint
  specialize cells hJoint
  intro hm hs
  dsimp only
  intro a b ha hab he hn η ε hη hε
  obtain ⟨C,D,hC,hD,hcell⟩ := cells hm hs a b ha hab he hn η hη
  filter_upwards [hcell,cost C D ε hC hD hε] with x hc hb
  intro w hw hodd hsplit hrough
  let l:ℝ := (2-4*a)/3-1/1000000
  let J:=range (Nat.log 2 (⌊2*x+2⌋₊-1)+1)
  let Q:=(Icc 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>
    let r:ℝ:=q
    P q∧x<r^3∧r^5≤(2*x)^2∧2*x<r^3∧r^5≤x^2∧a<log r/log x∧log r/log x≤b
  let I:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter P
  let F (q:ℕ):ℝ := ∑ n∈Icc 1 ⌊x^l⌋₊,w n*((∑ p∈I,if (p+2)%(q*n)=0 then (1:ℝ) else 0)-I.card/(φ (q*n):ℝ))
  let U:ℝ := (C*x/(log x)^3+D*(⌊2*x⌋₊:ℝ)^(3/4:ℝ))/log (⌊x⌋₊:ℝ)
  have inj (q:ℕ) (hq:q∈Q) : Nat.log 2 (q-1)∈J :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      (Nat.sub_le_sub_right (mem_Icc.mp (mem_filter.mp hq).1).2 1)))
  have pieces (j:ℕ)(hj:j∈J) :
      |∑ q∈Q.filter (fun q=>Nat.log 2 (q-1)=j),F q|≤U :=
    hc w hw hodd hsplit hrough j hj
  change |∑ q∈Q,F q|≤ε*(x/(log x)^2)
  rw [← sum_fiberwise_of_maps_to inj]
  calc
    _ ≤ ∑ j∈J, |∑ q∈Q.filter (fun q=>Nat.log 2 (q-1)=j),F q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j∈J,U := sum_le_sum pieces
    _ = (J.card:ℝ)*U := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := hb

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1
