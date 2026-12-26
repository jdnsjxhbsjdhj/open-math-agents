import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1
import Mathlib

/-! A uniform fourth moment on dyadic rectangles and its application to arbitrary
short interval subsets. The prime filter is restored in the last step. -/
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ n:ℕ,0<n→∀ ψ:ℝ→ℂ,ContDiff ℝ ∞ ψ→ψ 0=0→(∀ y,‖ψ y‖≤1)→(∀ y,2< |y|→ψ y=0)→∀ᶠ x:ℝ in atTop,let D:=x^(2/(n:ℝ));let E:=D^2
 ∀ (L I:ℕ)(A a:ℤ)(S Q:Finset ℕ)(T F:Finset ℤ)(N R q H θ c w C W:ℝ),
 let J:=Ico A (A+I)
 let Y(i:ℤ):=ψ (i/H)
 let B:=4*N*R
 let r:=N/q
 8≤L→1≤I→ -↑I≤A→A≤0→S.card≤L→(∀ s∈S,L≤ s∧s≤2*L)→a.natAbs=2→0<H→(I:ℝ)/H≤6→(∀ i∉J,Y i=0)→(|θ-round θ| *I)^2≤D→0<N→1/2≤R→1≤q→q≤N→16≤B→N≤x→R≤x→E≤L→(L:ℝ)≤x→0<c→0<w→w≤B*L→I*r*x≤c*w^2→E^48*c*w^2≤x*L→E^196*c^2*w^2*L^3≤x^2→E^197*(E^96)^7*c^16*w^23*L^8≤x^16→E^781*(E^96)^5*c^18*w^23*L^16≤x^18→C∈Set.Icc (N*R*L) (8*(N*R*L))→W∈Set.Icc 1 r→(∀ t∈T,|(t:ℝ)|≤B)→(∀ d∈Q,d/C∈Set.Icc 1 2)→(∀ f∈F,(f.natAbs:ℝ)∈Set.Icc W (5/4*W))→∀ u:ℕ→ℂ,(∀ s∈S,‖u s‖≤1)→(∑ d∈Q,∑ f∈F,if h:d=0 then 0 else
 letI:NeZero d:=⟨h⟩
 ∑ b∈T,if IsUnit (b:ZMod d) then
 ‖∑ s∈S,∑ i∈J,if s.Coprime a.natAbs∧d.Coprime s then
 conj (u s)*(Y i*fourierChar (θ*i))*ZMod.stdAddChar ((a:ZMod d)*(i:ZMod d)*(f:ZMod d)*((b:ZMod d)*(s:ZMod d))⁻¹) else 0‖^2
 else 0)≤((E^9)⁻¹)^2*(N^2*R^2*L^3)

def H2 : Prop :=
  (∀ n:ℕ,0<n→∀ ψ:ℝ→ℂ,ContDiff ℝ ∞ ψ→ψ 0=0→(∀ y,‖ψ y‖≤1)→(∀ y,2< |y|→ψ y=0)→∀ᶠ x:ℝ in atTop,let D:=x^(2/(n:ℝ));let E:=D^2
 ∀ (L I:ℕ)(A a:ℤ)(S Q:Finset ℕ)(T F:Finset ℤ)(N R q H θ c w C W:ℝ),
 let J:=Ico A (A+I)
 let Y(i:ℤ):=ψ (i/H)
 let B:=4*N*R
 let r:=N/q
 8≤L→1≤I→ -↑I≤A→A≤0→S.card≤L→(∀ s∈S,L≤ s∧s≤2*L)→a.natAbs=2→0<H→(I:ℝ)/H≤6→(∀ i∉J,Y i=0)→(|θ-round θ| *I)^2≤D→0<N→1/2≤R→1≤q→q≤N→16≤B→N≤x→R≤x→E≤L→(L:ℝ)≤x→0<c→0<w→w≤B*L→I*r*x≤c*w^2→E^48*c*w^2≤x*L→E^196*c^2*w^2*L^3≤x^2→E^197*(E^96)^7*c^16*w^23*L^8≤x^16→E^781*(E^96)^5*c^18*w^23*L^16≤x^18→C∈Set.Icc (N*R*L) (8*(N*R*L))→W∈Set.Icc 1 r→(∀ t∈T,|(t:ℝ)|≤B)→(∀ d∈Q,d/C∈Set.Icc 1 2)→(∀ f∈F,(f.natAbs:ℝ)∈Set.Icc W (5/4*W))→∀ u:ℕ→ℂ,(∀ s∈S,‖u s‖≤1)→(∑ d∈Q,∑ f∈F,if h:d=0 then 0 else
 letI:NeZero d:=⟨h⟩
 ∑ b∈T,if IsUnit (b:ZMod d) then
 ‖∑ s∈S,∑ i∈J,if s.Coprime a.natAbs∧d.Coprime s then
 conj (u s)*(Y i*fourierChar (θ*i))*ZMod.stdAddChar ((a:ZMod d)*(i:ZMod d)*(f:ZMod d)*((b:ZMod d)*(s:ZMod d))⁻¹) else 0‖^2
 else 0)≤((E^9)⁻¹)^2*(N^2*R^2*L^3)) →
  ∀ D:ℕ,∀ᶠ x:ℝ in atTop,∀ r ν m W:ℝ,1/1000≤ν→ν≤1/2→let l:=ν-1/1000000
 let v:=ν+r+m
 1/9≤ m→m≤2/7→0≤r→l+r≤4/9→2*v-m≤1-1/30000→2*v+3*m≤2-1/30000→23*v+8*m≤16-1/2500→23*v+16*m≤18-1/2500→∀ (Q:ℕ)(R U:ℝ)(V A S:Finset ℕ),
 1≤Q→0<R→0<U→(Q:ℝ)≤x^l→R≤x^r→U≤x^m→V⊆Icc Q (2*Q)→(∀ q∈V,q.Coprime 2)→(∀ i∈A,i.Coprime 2∧R≤ i∧(i:ℝ)≤2*R∧(i:ℝ)≤x^r)→(∀ i∈S,i.Coprime 2∧U≤ i∧(i:ℝ)≤3/2*U∧(i:ℝ)≤x^m)→∀ N:Finset ℕ,(∀ i∈N,x^ν≤(i:ℝ)∧(i:ℝ)≤2*x^ν)→  ∀ β g h:ℕ→ℝ,0<W→(∀ i∈N,|β i|≤W)→(∀ i∈A,|g i|≤1)→(∀ i∈S,|h i|≤1)→let F(p:ℕ×ℕ):=p.1*p.2
 let I:=(A ×ˢ S).image F
 let f(i:ℕ):=∑ p∈(A ×ˢ S).filter (fun p=>F p=i),g p.1*h p.2
 let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
 let c:=(𝓕 (fun y:ℝ=>(b y:ℂ)) 0).re
 let M:=x^(1-ν)
 let E(d e n k:ℕ):=if (n≠k∧n.Coprime k)∧n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then
 (∑ m∈Icc 0 ⌈3*M⌉₊,if Int.ModEq d ((m:ℤ)*n) (-2)∧Int.ModEq e ((m:ℤ)*k) (-2)
 then b (m/M) else 0)-M/(d.lcm e:ℝ)*c else 0
 (∑ q∈V,∑ i∈I,∑ j∈I,∑ n∈N,∑ k∈N,β n*β k*f i*f j*E (q*i) (q*j) n k)≤
 W^2*(x*x^ν/Q/(log x)^D)


section
set_option maxRecDepth 4500 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1.H3 := by
  intro rect applyRect D
  filter_upwards [applyRect rect D] with x hh
  intro t ν m W hv hv' l r v hm hmu hr hrl hd he hs hu Q R U V A S hQ hR hU hq hr' hu' hV ho hA hS z P N
  exact hh r ν m W hv hv' hm hmu hr hrl hd he hs hu Q R U V A S hQ hR hU hq hr' hu' hV ho hA hS N
    (fun _ h => ⟨(mem_filter.mp h).2.1.le,(mem_filter.mp h).2.2.1⟩)
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1
