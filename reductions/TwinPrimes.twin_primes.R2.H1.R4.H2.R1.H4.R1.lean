import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1
import Mathlib

/-! Recover the prime count from the ordered Heath–Brown boxes. One range uses two free coordinates. -/
-- Credit: @ZJU-LAPUTA

open Filter Finset Real
open scoped Classical Topology BigOperators Interval


open scoped ArithmeticFunction.zeta
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H4_R1

def H1 : Prop :=
  (∀ {q:ℕ} [NeZero q],Odd q→∀ c U V W Z:ℕ,
  let τ:ℝ:=q.divisors.card
  let D(n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0)
  ‖∑ i∈Ioc U V,∑ j∈Ioc W Z,(D (c*(i*j)):ℂ)‖≤
    4*((2*τ*(1+log q))*(2*((3+2*log q)*(τ*sqrt q))))) ∧
  ((∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→
    let P:=(Ioc 0 n).filter Nat.Prime
    |(∑ p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
    ∃ E:ℝ,|E|≤K/log n∧(∏ p∈P,(1-(1:ℝ)/p))=exp (-eulerMascheroniConstant)*exp E/log n) →
  Tendsto (fun n:ℕ=>(∏ p∈(range (n+1)).filter Nat.Prime,(1-(1:ℝ)/p))*log n)
    atTop (𝓝 (exp (-eulerMascheroniConstant))))

def H2 : Prop :=
  (∀ {q:ℕ} [NeZero q],Odd q→∀ c U V W Z:ℕ,
  let τ:ℝ:=q.divisors.card
  let D(n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0)
  ‖∑ i∈Ioc U V,∑ j∈Ioc W Z,(D (c*(i*j)):ℂ)‖≤
    4*((2*τ*(1+log q))*(2*((3+2*log q)*(τ*sqrt q))))) →
  (Tendsto (fun n:ℕ=>(∏ p∈(range (n+1)).filter Nat.Prime,(1-(1:ℝ)/p))*log n)
    atTop (𝓝 (exp (-eulerMascheroniConstant)))) →
  let A:=ArithmeticFunction ℝ
  ∀ K:ℝ,0≤K→∀ r>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ t:ℝ,t≤8/13→∀ w:A,(∀ n,|w n|≤1)→
  ∀ b:Bool,(∀ ν:ℝ,(if b then 1/1000 else 1/3-1/1000000)≤ν→
  ν≤(if b then 1/3+1/1000000 else 1/2)→
  let z:=x^(1/log (log x))
  let P:=∏ p∈((range (⌊z⌋₊+1)).filter Nat.Prime).filter (fun p:ℕ=>(p:ℝ)<z),p
  let y:=⌊(2*x)^(1/6:ℝ)⌋₊
  let μ:A:=⟨fun n=>if n≤y then (ArithmeticFunction.moebius:A) n else 0,by simp⟩
  let R(f:ArithmeticFunction ℝ)(b:Finset ℕ):A:=⟨fun n=>if n∈b∧n.Coprime P then f n else 0,by split_ifs <;> first | rfl | exact ArithmeticFunction.map_zero⟩
  ∀ (j:Fin 6) (b:List (Finset ℕ)) (l:List Bool) (T:Finset ℕ),
  (∀ B∈b,∃ i k,B=Ioc i k)→l.length=2*(j.val+1)→
  (∀ m∈T,x^(1-ν)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-ν)∧m.Coprime P)→
  let F:=List.replicate (j.val+1) μ++List.replicate j.val (ζ:A)++[ArithmeticFunction.log]
  let W(c:Bool):=((((F.zipWith R b).zip l).filter (fun p=>p.2==c)).map Prod.fst).prod
  let N:=(Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime P)
  let F(m n:ℕ):=W true m*W false n
  |∑ d∈Icc 1 ⌊x^t⌋₊,w d*(if Int.gcd (-2) d=1 then
   (∑ m∈T,∑ n∈N,if Int.ModEq d ((m:ℤ)*n) (-2) then F m n else 0)-
   (∑ m∈T,∑ n∈N,if (m*n).Coprime d then F m n else 0)/(d.totient:ℝ) else 0)|≤K*x/(log x)^906694364710971881030211)→
  let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  |∑ d∈(Icc 1 ⌊x^t⌋₊).filter (fun d=>d.Coprime 2),
  w d*((∑ p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(x/(log x)^2)

section
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1.H4 := by
  intro hi hr hm
  exact hr hi.1 (hi.2 hm)

end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H4_R1
