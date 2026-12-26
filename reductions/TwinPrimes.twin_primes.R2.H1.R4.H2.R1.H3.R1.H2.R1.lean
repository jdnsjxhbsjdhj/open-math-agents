import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H3_R1
import Mathlib

/-! The translated inverse sum, a short interval bound for reciprocal phases,
and their application to the physical contribution of the two-factor boxes. -/
open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∃ C>(0:ℝ),∀ (q:ℕ)[NeZero q](d:ℤ)(x y:ℝ),x≤y→y-x≤q→
  ‖∑ i∈Ioc ⌊x⌋ ⌊y⌋,let u:ZMod q:=i
    if IsUnit u then ZMod.stdAddChar ((d:ZMod q)*u⁻¹) else 0‖≤C*sqrt (q.gcd d.natAbs)*(q:ℝ)^(1/2+1/1000:ℝ)

def H2 : Prop :=
  (let w:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
 ∀ e>(0:ℝ),∀ k:ℕ,∃ V≥(0:ℝ),∃ W>(0:ℝ),∀ (E R C D M L S a:ℝ)(T:Finset ((ℕ×ℕ)×ℤ)),
 let Q:=T.image Prod.fst
 let I:=(Icc (-(⌊16*R^4/E^10⌋₊:ℤ)) (⌊16*R^4/E^10⌋₊:ℤ)).erase 0
 4096≤E→1≤R→E^12≤R^2→16≤C→0<D→0<M→R^4*E^256≤M→R^5*C*E^256≤M^2→
 (R^8)^e≤E→1+log (C^2*R^6)≤E→1≤D→12*C≤D*E^8→18*C^2*R^2≤E^k→R^4≤16*L→L≤R^4→R^2≤4*S→S≤R^2→
 (∀ q:Q,let u:=q.val.1;let s:=q.val.2
 1<u∧0< s∧u.Coprime s∧((u*s:ℕ):ℝ)∈Set.Icc L (2*L)∧(u:ℝ)≤R^2∧(s:ℝ)∈Set.Icc S (2*S)∧
 ((u*s).divisors.card:ℝ)≤E)→(Q.card:ℝ)≤R^4→0≤a→a≤1→
 (∀ i∈I,(i.natAbs.divisors.card:ℝ)≤E)→(∀ y∈T,y.2∈I)→∀ g:(ℕ×ℕ)×ℤ→ℂ,
 ‖∑ y∈T,g y*(let u:=y.1.1;let s:=y.1.2
 ∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,(w (r/C):ℂ)*∑ j∈Icc 0 ⌈a*r+3*D⌉₊,(w ((j-a*r)/D):ℂ)*
 if (u*j*1).Coprime (r*s) then fourier 1 (((y.2:ℝ)*((u*j*1).gcdA (r*s):ℝ)/((r:ℝ)*s):ℝ):UnitAddCircle) else 0)‖≤
 V*(D*M/E^86)*sqrt (∑ y∈T,‖g y‖^2)+(∑ y∈T,‖g y‖)*(W*D*E))→
  (∃ C>(0:ℝ),∀ (q:ℕ)[NeZero q](d:ℤ)(x y:ℝ),x≤y→y-x≤q→
 ‖∑ i∈Ioc ⌊x⌋ ⌊y⌋,let u:ZMod q:=i
 if IsUnit u then ZMod.stdAddChar ((d:ZMod q)*u⁻¹) else 0‖≤C*sqrt (q.gcd d.natAbs)*(q:ℝ)^(1/2+1/1000:ℝ))→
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

section
set_option maxRecDepth 4500 in
set_option maxHeartbeats 5500000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H3_R1.H2 := by
  intro reciprocal applyBound hRows
  exact applyBound (InversePhase.estimate_of_uniform hRows) reciprocal

end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H3_R1_H2_R1
