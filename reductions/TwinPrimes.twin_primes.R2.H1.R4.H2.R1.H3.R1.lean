import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1
import Mathlib

/-! Separate the outer absolute mean, the rough inner oscillation and the restoration
of density and square factors on the original Heath–Brown boxes. -/
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped Classical
open InversePhase renaming rowCost → ρ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H3_R1

def H1 : Prop :=
  (∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ c>(0:ℝ),∀ x≥(3:ℝ),
   (∑ q∈Icc 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,
     |({p:ℕ|p.Prime∧(p:ZMod q)=a∧p≤x}.ncard:ℝ)-(Nat.primeCounting ⌊x⌋₊:ℝ)/q.totient|)≤c*x/(log x)^A) →
  let A:=ArithmeticFunction ℝ
  ∀ k:ℕ,∃ D>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ ν:ℝ,3/7-1/40000≤ν→ν≤1/2→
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
  let α:=W true
  let β:=W false
  let Z:=((1+log (2*x))*(log x)^2)^12
  let V:=(Icc 1 ⌊x^(ν-1/2000000000)⌋₊).filter fun q=>(2:ℕ).Coprime q
  let S:=N.filter Squarefree
  (∀ m∈T,|α m|≤Z)∧(∀ n∈N,|β n|≤Z)∧
  ∀ f:ArithmeticFunction ℝ,(∀ q,|f q|≤1)→|∑ q∈V,f q*((∑ m∈T,∑ n∈S,if Int.ModEq q ((m:ℤ)*n) (-2) then α m*β n else 0)-
   (∑ m∈T,∑ n∈S,if (m*n).Coprime q then α m*β n else 0)/(q.totient:ℝ))|≤D*x/(log x)^(k+1)

def H2 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  let A:=ArithmeticFunction ℝ
  let t:ℝ:=4/7-1/50000
  ∀ η>(0:ℝ),∀ k:ℕ,∃ C>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ ν:ℝ,3/7-1/40000≤ν→ν≤1/2→
  ∀ f g:ArithmeticFunction ℝ,(∀ n,|f n|≤1)→(∀ n,|g n|≤1)→
  (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))→
  let z:=x^(1/log (log x))
  let P:=∏ p∈((range (⌊z⌋₊+1)).filter Nat.Prime).filter (fun p:ℕ=>(p:ℝ)<z),p
  let N:=(Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime P)
  let S:=N.filter Squarefree
  let V:=(Icc 1 ⌊x^(ν-1/2000000000)⌋₊).filter fun q=>(2:ℕ).Coprime q
  let U:=((Icc 1 ⌊x^(t-ν+1/2000000000+1/2000000000)⌋₊).filter fun r=>(2:ℕ).Coprime r).filter fun r=>g r≠0
  let Z:=((1+log (2*x))*(log x)^2)^12
  ∀ (T:Finset ℕ)(α β:ℕ→ℝ),(∀ m∈T,x^(1-ν)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-ν))→
  (∀ m∈T,|α m|≤Z)→(∀ n∈N,|β n|≤Z)→
  let I(q y:ℕ):ℝ:=if q∣y+2 then 1 else 0
  |∑ m∈T,∑ n∈S,α m*β n*(∑ q∈V,∑ r∈U,f q*g r*(I (q*r) (m*n)-
    (if n.Coprime r then 1/(r:ℝ) else 0)*I q (m*n)))|≤C*x/(log x)^k

def H3 : Prop :=
  let A:=ArithmeticFunction ℝ
  let t:ℝ:=4/7-1/50000
  ∀ η>(0:ℝ),∀ k:ℕ,∃ J>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ ν:ℝ,3/7-1/40000≤ν→ν≤1/2→
  let B(f:A)(a:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤x^a
  ∀ w f g:A,B w t→B f (ν-1/2000000000)→B g (t-ν+1/2000000000+1/2000000000)→
  (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))→w=f*g→
  let z:=x^(1/log (log x))
  let P:=∏ p∈((range (⌊z⌋₊+1)).filter Nat.Prime).filter (fun p:ℕ=>(p:ℝ)<z),p
  let N:=(Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime P)
  let S:=N.filter Squarefree
  let V:=(Icc 1 ⌊x^(ν-1/2000000000)⌋₊).filter fun q=>(2:ℕ).Coprime q
  let U:=((Icc 1 ⌊x^(t-ν+1/2000000000+1/2000000000)⌋₊).filter fun r=>(2:ℕ).Coprime r).filter fun r=>g r≠0
  let Z:=((1+log (2*x))*(log x)^2)^12
  ∀ (T:Finset ℕ)(α β:ℕ→ℝ),(∀ m∈T,x^(1-ν)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-ν))→
  (∀ m∈T,|α m|≤Z)→(∀ n∈N,|β n|≤Z)→∀ C D:ℝ,0<D→
  (|∑ q∈V,f q*((∑ m∈T,∑ n∈S,if Int.ModEq q ((m:ℤ)*n) (-2) then α m*β n else 0)-
   (∑ m∈T,∑ n∈S,if (m*n).Coprime q then α m*β n else 0)/(q.totient:ℝ))|≤D*x/(log x)^(k+1))→
  (let I(q y:ℕ):ℝ:=if q∣y+2 then 1 else 0
  |∑ m∈T,∑ n∈S,α m*β n*(∑ q∈V,∑ r∈U,f q*g r*(I (q*r) (m*n)-
    (if n.Coprime r then 1/(r:ℝ) else 0)*I q (m*n)))|≤C*x/(log x)^k)→
  let F(m n:ℕ):=α m*β n
  |∑ d∈Icc 1 ⌊x^t⌋₊,w d*(if Int.gcd (-2) d=1 then
   (∑ m∈T,∑ n∈N,if Int.ModEq d ((m:ℤ)*n) (-2) then F m n else 0)-
   (∑ m∈T,∑ n∈N,if (m*n).Coprime d then F m n else 0)/(d.totient:ℝ) else 0)|≤(J+C+2*D)*x/(log x)^k

section
set_option maxRecDepth 4500 in
set_option maxHeartbeats 5500000 in
theorem main : H1 → H2 → H3 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1.H3 := by
  intro houter hpairs hglue hRows
  specialize hpairs hRows
  intro hp
  dsimp only at houter hpairs hglue ⊢
  intro η hη
  let k:ℕ:=906694364710971881030211
  obtain ⟨D,hD,h₁⟩ := houter hp k
  obtain ⟨C,hC,h₂⟩ := hpairs η hη k
  obtain ⟨J,hJ,h₃⟩ := hglue η hη k
  refine ⟨J+C+2*D,by positivity,?_⟩
  filter_upwards [h₁,h₂,h₃] with x ho hu hc
  intro w hw hsplit ν hν hν' j b l T hb hl ht
  obtain ⟨f,g,hf,hg,hr,he⟩ := hsplit ν (1/2000000000)
    (by linarith only [hν]) (by linarith only [hν']) (by norm_num) (by norm_num)
  obtain ⟨ha,hb',hv⟩ := ho ν hν hν' j b l T hb hl ht
  have hm (m : ℕ) (h : m ∈ T) := And.intro (ht m h).1 (ht m h).2.1
  exact hc ν hν hν' w f g hw hf hg hr he T _ _ hm ha hb' C D hD (hv f hf.1)
    (hu ν hν hν' f g hf.1 hg.1 hr T _ _ hm ha hb')

end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H3_R1
