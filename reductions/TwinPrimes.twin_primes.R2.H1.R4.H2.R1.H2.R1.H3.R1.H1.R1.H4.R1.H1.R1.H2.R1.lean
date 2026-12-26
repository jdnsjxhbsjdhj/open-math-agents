import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
import Mathlib
/-! Split the fourth moment by its modulus period. -/
open Filter Finset Real
open scoped BigOperators Classical ComplexConjugate Topology ContDiff

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n:ℕ,0<n→∀ ψ:ℝ→ℂ,ContDiff ℝ ∞ ψ→ψ 0=0→(∀ y,‖ψ y‖≤1)→(∀ y,2< |y|→ψ y=0)→∀ j:ℕ,∀ᶠ x:ℝ in atTop,let D:=x^(2/(n:ℝ));let E:=D^2
 ∀ (L Z:ℕ)(A a:ℤ)(S:Finset ℕ)(T:Finset ℤ)(N R q H θ C W:ℝ),
 let J:=Ico A (A+Z)
 let Y(i:ℤ):=ψ (i/H)
 let B:=4*N*R
 let r:=N/q
 8≤L→1≤Z→ -↑Z≤A→A≤0→S.card≤L→(∀ s∈S,L≤ s∧s≤2*L)→a.natAbs=2→0<H→(Z:ℝ)/H≤6→(∀ i∉J,Y i=0)→0<N→1/2≤R→1≤q→q≤N→16≤B→N≤x→R≤x→E≤L→(L:ℝ)≤x→E^48*Z*r≤L→E^196*Z^2*L*r^2≤B^2→C∈Set.Icc (N*R*L) (8*(N*R*L))→W∈Set.Icc 1 r→(∀ t∈T,|(t:ℝ)|≤B)→∀ u:ℕ→ℂ,(∀ s∈S,‖u s‖≤1)→
 ∀ d∈Icc 1 ⌊5/4*W⌋₊,
 let C₀:=C/d;let W₀:=W/d
 let k₀:=⌊5/4*W₀⌋₊
 let F₀:=(Icc (-(k₀:ℤ)) (k₀:ℤ)).filter (fun f=>W₀≤(f.natAbs:ℝ))
 let Q₀:=Icc ⌈C₀/2⌉₊ ⌊4*C₀⌋₊
 let v(i:ℤ):=Y i*fourierChar (θ*i)
 let w(s:ℕ):=if d.Coprime s then u s else 0
 let g(x:ℝ):=smoothTransition (2*x-1)*smoothTransition ((4-x)/2)/4
 let V(c:ℕ)(f:ℤ):ℝ:=if h:c=0 then 0 else letI:NeZero c:=⟨h⟩
 ∑ t∈T,if IsUnit (t:ZMod c)∧IsUnit (f:ZMod c) then
  ‖∑ s∈S,∑ i∈J,if s.Coprime a.natAbs∧c.Coprime s then
   conj (w s)*(v i)*ZMod.stdAddChar ((a:ZMod c)*(i:ZMod c)*(f:ZMod c)*((t:ZMod c)*(s:ZMod c))⁻¹)
   else 0‖^2 else 0
 C₀<64*((j:ℝ)+1)*B→(∑ f∈F₀,∑ c∈Q₀,g (c/C₀)*V c f)≤E^3*(E^48)⁻¹*B^2*L^3/d

def H2 : Prop :=
  ∀ n:ℕ,0<n→∀ ψ:ℝ→ℂ,ContDiff ℝ ∞ ψ→ψ 0=0→(∀ y,‖ψ y‖≤1)→(∀ y,2< |y|→ψ y=0)→∀ j:ℕ,∀ᶠ x:ℝ in atTop,let D:=x^(2/(n:ℝ));let E:=D^2
 ∀ (L Z:ℕ)(A a:ℤ)(S:Finset ℕ)(T:Finset ℤ)(N R q H θ C W:ℝ),
 let J:=Ico A (A+Z)
 let Y(i:ℤ):=ψ (i/H)
 let B:=4*N*R
 let r:=N/q
 8≤L→1≤Z→ -↑Z≤A→A≤0→S.card≤L→(∀ s∈S,L≤ s∧s≤2*L)→a.natAbs=2→0<H→(Z:ℝ)/H≤6→(∀ i∉J,Y i=0)→0<N→1/2≤R→1≤q→q≤N→16≤B→N≤x→R≤x→E≤L→(L:ℝ)≤x→E^48*Z*r≤L→E^196*Z^2*L*r^2≤B^2→C∈Set.Icc (N*R*L) (8*(N*R*L))→W∈Set.Icc 1 r→(∀ t∈T,|(t:ℝ)|≤B)→∀ u:ℕ→ℂ,(∀ s∈S,‖u s‖≤1)→
 ∀ d∈Icc 1 ⌊5/4*W⌋₊,
 let C₀:=C/d;let W₀:=W/d
 let R₀:=⌊C₀/(64*((j:ℝ)+1)*B)⌋₊
 let k₀:=⌊5/4*W₀⌋₊
 let F₀:=(Icc (-(k₀:ℤ)) (k₀:ℤ)).filter (fun f=>W₀≤(f.natAbs:ℝ))
 let Q₀:=Icc ⌈C₀/2⌉₊ ⌊4*C₀⌋₊
 let v(i:ℤ):=Y i*fourierChar (θ*i)
 let w(s:ℕ):=if d.Coprime s then u s else 0
 let g(x:ℝ):=smoothTransition (2*x-1)*smoothTransition ((4-x)/2)/4
 let β:ℕ→ℤ→ℂ:=Nat.rec (fun k=>if k=0 then (R₀:ℂ) else 0)
  (fun _ v k=>(R₀:ℂ)⁻¹^2*∑ i∈range R₀,∑ j∈range R₀,v (k-((i:ℤ)-j)))
 let K:=(Icc (-(((j+1)*R₀:ℕ):ℤ)) (((j+1)*R₀:ℕ):ℤ)).erase 0
 let a₀(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ):ℤ:=p.2.1.1*p.1.1-p.2.1.2*p.1.2
 let U:=((S×ˢS)×ˢ((J×ˢJ)×ˢF₀)).filter (fun p=>
  (p.1.1*p.1.2).Coprime a.natAbs∧a₀ p≠0)
 let k(c q:ℕ)(t h d:ℤ):ℂ:=if hc:c=0 then 0 else letI:NeZero c:=⟨hc⟩
 ∑ x:ZMod c,if IsUnit x then
  ZMod.stdAddChar ((t:ZMod c)*(h:ZMod c)*(q:ZMod c)⁻¹*x+(d:ZMod c)*x⁻¹) else 0
 let U₀:ℂ:=((C₀/R₀/C₀:ℝ):ℂ)*∑ p∈U,∑ h∈K,
  (w p.1.1*conj (w p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*
  ∑ c∈Q₀,if c.Coprime (p.1.1*p.1.2) then
   β (j+1) h*(g ((c:ℝ)/C₀):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (a*a₀ p) else 0
 (64*((j:ℝ)+1)*B≤C₀→‖U₀‖≤E^25*(E^48)⁻¹*B^2*L^3/d)→
 let V(c:ℕ)(f:ℤ):ℝ:=if h:c=0 then 0 else letI:NeZero c:=⟨h⟩
 ∑ t∈T,if IsUnit (t:ZMod c)∧IsUnit (f:ZMod c) then
  ‖∑ s∈S,∑ i∈J,if s.Coprime a.natAbs∧c.Coprime s then
   conj (w s)*(v i)*ZMod.stdAddChar ((a:ZMod c)*(i:ZMod c)*(f:ZMod c)*((t:ZMod c)*(s:ZMod c))⁻¹)
   else 0‖^2 else 0
 64*((j:ℝ)+1)*B≤C₀→(∑ f∈F₀,∑ c∈Q₀,g (c/C₀)*V c f)≤E^28*(E^48)⁻¹*B^2*L^3/d

section
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro long short n hn ψ hψ hz hnorm hsupport j
  filter_upwards [long n hn ψ hψ hz hnorm hsupport j,
    short n hn ψ hψ hz hnorm hsupport j,eventually_ge_atTop (1:ℝ)] with x hl hs hx
  intro D E L Z A a S T N R q H θ C W J Y B r
  intro hL hZ hA hA' hS hS' ha hH hH' hY hN hR hq hqN hB hNX hRX hE hLX h₁ h₂
  intro hC hW hT u hu d hd C₀ W₀ R₀ k₀ F₀ Q₀ v w g β K a₀ U k U₀ hShort V
  by_cases hcut : 64*((j:ℝ)+1)*B ≤ C₀
  · exact hs L Z A a S T N R q H θ C W hL hZ hA hA' hS hS' ha hH hH' hY hN hR hq hqN
      hB hNX hRX hE hLX h₁ h₂ hC hW hT u hu d hd hShort hcut
  have h := hl L Z A a S T N R q H θ C W hL hZ hA hA' hS hS' ha hH hH' hY hN hR hq hqN
    hB hNX hRX hE hLX h₁ h₂ hC hW hT u hu d hd (lt_of_not_ge hcut)
  have hE₀ : 1 ≤ E := one_le_pow₀ (one_le_rpow hx (by positivity))
  have he : 0 ≤ E := zero_le_one.trans hE₀
  have hpow : E^3 ≤ E^28 := pow_le_pow_right₀ hE₀ (by decide)
  exact h.trans (by gcongr)

end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
