import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/-! Add the smooth Fourier shelves for each complementary divisor. -/
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n:ℕ,0<n→∀ ψ:ℝ→ℂ,ContDiff ℝ ∞ ψ→ψ 0=0→(∀ y,‖ψ y‖≤1)→(∀ y,2< |y|→ψ y=0)→∃ j:ℕ,∀ᶠ x:ℝ in atTop,let D:=x^(2/(n:ℝ));let E:=D^2
 ∀ (L Z:ℕ)(A a:ℤ)(S:Finset ℕ)(N R q H θ C W:ℝ),
 let J:=Ico A (A+Z)
 let Y(i:ℤ):=ψ (i/H)
 let B:=4*N*R
 let r:=N/q
 8≤L→1≤Z→ -↑Z≤A→A≤0→S.card≤L→(∀ s∈S,L≤ s∧s≤2*L)→a.natAbs=2→0<H→(Z:ℝ)/H≤6→(∀ i∉J,Y i=0)→(|θ-round θ| *Z)^2≤D→0<N→1/2≤R→1≤q→q≤N→16≤B→N≤x→R≤x→E≤L→(L:ℝ)≤x→E^48*Z*r≤L→E^196*Z^2*L*r^2≤B^2→E^197*Z^2*r^9≤L*B^2→E^781*Z^8*L^3*r^13≤B^8→C∈Set.Icc (N*R*L) (8*(N*R*L))→W∈Set.Icc 1 r→∀ u:ℕ→ℂ,(∀ s∈S,‖u s‖≤1)→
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
 let G(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ)(h:ℤ):ℂ:=((C₀/R₀/C₀:ℝ):ℂ)*
  ((w p.1.1*conj (w p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*
   ∑ c∈Q₀,if c.Coprime (p.1.1*p.1.2) then
    β (j+1) h*(g ((c:ℝ)/C₀):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (a*a₀ p) else 0)
 let b(i:ℕ)(h:ℤ):ℂ:=let z:ℝ:=h.natAbs/(5/4:ℝ)^i;
  (smoothTransition (5*z-4)-smoothTransition (5*(z/(5/4))-4):ℝ)
 64*((j:ℝ)+1)*B≤C₀→∀ i:ℕ,4/5*(5/4:ℝ)^i<((j+1)*R₀:ℕ)→
 ‖∑ p∈U,∑ h∈K,G p h*b i h‖≤E^23*(E^48)⁻¹*B^2*L^3/d

def H2 : Prop :=
  ∀ n:ℕ,0<n→∀ᶠ x:ℝ in atTop,let E:=(x^(2/(n:ℝ)))^2
 ∀ {P:Type}(S:Finset P)(A:P→ℤ→ℂ)(M:ℕ)(D:ℝ),
 let K:=(Icc (-(M:ℤ)) (M:ℤ)).erase 0
 let b(i:ℕ)(h:ℤ):ℂ:=let z:ℝ:=h.natAbs/(5/4:ℝ)^i;
  (smoothTransition (5*z-4)-smoothTransition (5*(z/(5/4))-4):ℝ)
 (M:ℝ)≤x→0≤D→
 (∀ i:ℕ,4/5*(5/4:ℝ)^i<M→‖∑ f∈S,∑ h∈K,A f h*b i h‖≤D)→
 ‖∑ f∈S,∑ h∈K,A f h‖≤E^2*D

section
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro hShelf hSum n hn ψ hψ hz hnorm hsupport
  obtain ⟨j,hj⟩ := hShelf n hn ψ hψ hz hnorm hsupport
  refine ⟨j,?_⟩
  filter_upwards [hj,hSum n hn] with x hj hSum
  intro D E L Z A a S N R q H θ C W J Y B r
  intro hL hZ hA hA' hS hS' ha hH hH' hY hθ hN hR hq hqN hB hNX hRX hE hLX h₁ h₂ h₃ h₄
  intro hC hW u hu d hd C₀ W₀ R₀ k₀ F₀ Q₀ v w g β K a₀ U k U₀ hcut
  have hb : 0 < B := (by norm_num : (0:ℝ)<16).trans_le hB
  have hR₁ : 0 < R := by linarith only [hR]
  have hL₀ : 0 ≤ (L:ℝ) := Nat.cast_nonneg L
  have hc : 0 ≤ C := (mul_nonneg (mul_nonneg hN.le hR₁.le) hL₀).trans hC.1
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
  have hC₀ : 0 ≤ C₀ := div_nonneg hc (zero_le_one.trans hd₁)
  have hC₁ : C₀ ≤ 2*B*L := (div_le_self hc hd₁).trans (hC.2.trans_eq (by dsimp only [B]; ring))
  have hj₀ : 0 < (j:ℝ)+1 := by positivity
  have hR₀ : (R₀:ℝ) ≤ C₀/(64*((j:ℝ)+1)*B) := Nat.floor_le (by positivity)
  have hM : (((j+1)*R₀:ℕ):ℝ)≤x := by
    push_cast
    calc
      _ ≤ ((j:ℝ)+1)*(C₀/(64*((j:ℝ)+1)*B)) := mul_le_mul_of_nonneg_left hR₀ hj₀.le
      _ = C₀/(64*B) := by field_simp [hb.ne',hj₀.ne'] <;> ring
      _ ≤ (2*B*L)/(64*B) := div_le_div_of_nonneg_right hC₁ (by positivity)
      _ = (L:ℝ)/32 := by field_simp [hb.ne'] <;> ring
      _ ≤ L := by linarith only [hL₀]
      _ ≤ x := hLX
  let G(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ)(h:ℤ):ℂ:=((C₀/R₀/C₀:ℝ):ℂ)*
    ((w p.1.1*conj (w p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*
     ∑ c∈Q₀,if c.Coprime (p.1.1*p.1.2) then
      β (j+1) h*(g ((c:ℝ)/C₀):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (a*a₀ p) else 0)
  have hLoc := hj L Z A a S N R q H θ C W hL hZ hA hA' hS hS' ha hH hH' hY hθ hN hR hq hqN hB
    hNX hRX hE hLX h₁ h₂ h₃ h₄ hC hW u hu d hd hcut
  have h := hSum U G ((j+1)*R₀) (E^23*(E^48)⁻¹*B^2*(L:ℝ)^3/d)
    hM (by positivity) hLoc
  have hEq : U₀ = ∑ p∈U,∑ h∈K,G p h := by
    unfold U₀
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
  rw [hEq]
  exact h.trans_eq (by ring)
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
