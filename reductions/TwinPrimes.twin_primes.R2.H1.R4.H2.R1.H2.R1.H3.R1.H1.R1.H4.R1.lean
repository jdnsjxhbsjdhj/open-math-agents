import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! Remove the common divisor of each modulus and signed frequency. -/
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ n:ℕ,0<n→∀ ψ:ℝ→ℂ,ContDiff ℝ ∞ ψ→ψ 0=0→(∀ y,‖ψ y‖≤1)→(∀ y,2< |y|→ψ y=0)→∀ᶠ x:ℝ in atTop,let D:=x^(2/(n:ℝ));let E:=D^2
 ∀ (L Z:ℕ)(A a:ℤ)(S:Finset ℕ)(T:Finset ℤ)(N R q H θ C W:ℝ),
 let J:=Ico A (A+Z)
 let Y(i:ℤ):=ψ (i/H)
 let B:=4*N*R
 let r:=N/q
 8≤L→1≤Z→ -↑Z≤A→A≤0→S.card≤L→(∀ s∈S,L≤ s∧s≤2*L)→a.natAbs=2→0<H→(Z:ℝ)/H≤6→(∀ i∉J,Y i=0)→(|θ-round θ| *Z)^2≤D→0<N→1/2≤R→1≤q→q≤N→16≤B→N≤x→R≤x→E≤L→(L:ℝ)≤x→E^48*Z*r≤L→E^196*Z^2*L*r^2≤B^2→E^197*Z^2*r^9≤L*B^2→E^781*Z^8*L^3*r^13≤B^8→C∈Set.Icc (N*R*L) (8*(N*R*L))→W∈Set.Icc 1 r→(∀ t∈T,|(t:ℝ)|≤B)→∀ u:ℕ→ℂ,(∀ s∈S,‖u s‖≤1)→
 let U(e:Bool)(w:ℕ→ℂ)(c:ℕ)(f:ℤ):ℝ:=if h:c=0 then 0 else letI:NeZero c:=⟨h⟩
 ∑ t∈T,let b:=‖∑ s∈S,∑ i∈J,if s.Coprime a.natAbs∧c.Coprime s then
   conj (w s)*(Y i*fourierChar (θ*i))*ZMod.stdAddChar ((a:ZMod c)*(i:ZMod c)*(f:ZMod c)*((t:ZMod c)*(s:ZMod c))⁻¹)
   else 0‖^2
  match e with
  | false => if IsUnit (t:ZMod c) then b else 0
  | true => if IsUnit (t:ZMod c)∧IsUnit (f:ZMod c) then b else 0
 let R₀:=E^28*(E^48)⁻¹*B^2*L^3
 let p(x:ℝ):=smoothTransition (2*x-1)*smoothTransition ((4-x)/2)/4
 let D₀:=Icc 1 ⌊5/4*W⌋₊
 let M(d:ℕ):=let c:=C/d;let w:=W/d;let k:=⌊5/4*w⌋₊
   ∑ f∈(Icc (-(k:ℤ)) (k:ℤ)).filter (fun f=>w≤(f.natAbs:ℝ)),
   ∑ m∈Icc ⌈c/2⌉₊ ⌊4*c⌋₊,p (m/c)*U true (fun s=>if d.Coprime s then u s else 0) m f
 (∀ d∈D₀,M d≤R₀/(d:ℝ))

def H2 : Prop :=
  ∀ n:ℕ,0<n→∀ ψ:ℝ→ℂ,ContDiff ℝ ∞ ψ→ψ 0=0→(∀ y,‖ψ y‖≤1)→(∀ y,2< |y|→ψ y=0)→∀ᶠ x:ℝ in atTop,let D:=x^(2/(n:ℝ));let E:=D^2
 ∀ (L Z:ℕ)(A a:ℤ)(S:Finset ℕ)(T:Finset ℤ)(N R q H θ C W:ℝ),
 let J:=Ico A (A+Z)
 let Y(i:ℤ):=ψ (i/H)
 let B:=4*N*R
 let r:=N/q
 8≤L→1≤Z→ -↑Z≤A→A≤0→S.card≤L→(∀ s∈S,L≤ s∧s≤2*L)→a.natAbs=2→0<H→(Z:ℝ)/H≤6→(∀ i∉J,Y i=0)→(|θ-round θ| *Z)^2≤D→0<N→1/2≤R→1≤q→q≤N→16≤B→N≤x→R≤x→E≤L→(L:ℝ)≤x→E^48*Z*r≤L→E^196*Z^2*L*r^2≤B^2→E^197*Z^2*r^9≤L*B^2→E^781*Z^8*L^3*r^13≤B^8→C∈Set.Icc (N*R*L) (8*(N*R*L))→W∈Set.Icc 1 r→(∀ t∈T,|(t:ℝ)|≤B)→∀ u:ℕ→ℂ,(∀ s∈S,‖u s‖≤1)→
 let U(e:Bool)(w:ℕ→ℂ)(c:ℕ)(f:ℤ):ℝ:=if h:c=0 then 0 else letI:NeZero c:=⟨h⟩
 ∑ t∈T,let b:=‖∑ s∈S,∑ i∈J,if s.Coprime a.natAbs∧c.Coprime s then
   conj (w s)*(Y i*fourierChar (θ*i))*ZMod.stdAddChar ((a:ZMod c)*(i:ZMod c)*(f:ZMod c)*((t:ZMod c)*(s:ZMod c))⁻¹)
   else 0‖^2
  match e with
  | false => if IsUnit (t:ZMod c) then b else 0
  | true => if IsUnit (t:ZMod c)∧IsUnit (f:ZMod c) then b else 0
 let R₀:=E^28*(E^48)⁻¹*B^2*L^3
 let p(x:ℝ):=smoothTransition (2*x-1)*smoothTransition ((4-x)/2)/4
 let D₀:=Icc 1 ⌊5/4*W⌋₊
 let M(d:ℕ):=let c:=C/d;let w:=W/d;let k:=⌊5/4*w⌋₊
   ∑ f∈(Icc (-(k:ℤ)) (k:ℤ)).filter (fun f=>w≤(f.natAbs:ℝ)),
   ∑ m∈Icc ⌈c/2⌉₊ ⌊4*c⌋₊,p (m/c)*U true (fun s=>if d.Coprime s then u s else 0) m f
 (∀ d∈D₀,M d≤R₀/(d:ℝ))→
 ∀ (Q:Finset ℕ)(F:Finset ℤ),(∀ d∈Q,d/C∈Set.Icc 1 2)→(∀ f∈F,(f.natAbs:ℝ)∈Set.Icc W (5/4*W))→(∑ c∈Q,∑ f∈F,U false u c f)≤((E^9)⁻¹)^2*(N^2*R^2*L^3)

section
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro reduced finish _ _ n hn ψ hψ hz hψnorm hψsupp
  filter_upwards [reduced n hn ψ hψ hz hψnorm hψsupp,finish n hn ψ hψ hz hψnorm hψsupp] with x hr hf
  intro D E L Z A a S Q T F N R q H θ C W J Y B r
  intro hL hZ hA hA' hS hS' ha hH hH' hY hθ hN hR hq hqN hB hNX hRX hE hLX h₁ h₂ h₃ h₄
  intro hC hW hT hQ hF u hu
  have hLocal := hr L Z A a S T N R q H θ C W hL hZ hA hA' hS hS' ha hH hH' hY hθ hN hR hq hqN
    hB hNX hRX hE hLX h₁ h₂ h₃ h₄ hC hW hT u hu
  exact hf L Z A a S T N R q H θ C W hL hZ hA hA' hS hS' ha hH hH' hY hθ hN hR hq hqN
    hB hNX hRX hE hLX h₁ h₂ h₃ h₄ hC hW hT u hu hLocal Q F hQ hF
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
