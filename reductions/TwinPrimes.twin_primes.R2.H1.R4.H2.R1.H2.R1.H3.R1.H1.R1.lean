import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1
import Mathlib

/- Separate the rectangular estimate by the length of the reciprocal sum.
The inequalities below compute the two scale ranges from the original parameters. -/
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff

open Finset MeasureTheory Real
open scoped Interval SchwartzMap ContDiff

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ p k:ℕ,∀ hp:p.Prime,∀ a d:ℤ,(¬ (p:ℤ)∣a∨¬ (p:ℤ)∣d)→
  letI:NeZero (p^k):=⟨pow_ne_zero _ hp.ne_zero⟩
  ‖∑ u:ZMod (p^k),if IsUnit u then
    ZMod.stdAddChar ((a:ZMod (p^k))*u+(d:ZMod (p^k))*u⁻¹) else 0‖
  ≤ ((k+1:ℕ):ℝ)*Real.sqrt (p^k:ℕ)

def H2 : Prop :=
  (∀ p k:ℕ,∀ hp:p.Prime,∀ a d:ℤ,(¬ (p:ℤ)∣a∨¬ (p:ℤ)∣d)→
  letI:NeZero (p^k):=⟨pow_ne_zero _ hp.ne_zero⟩
  ‖∑ u:ZMod (p^k),if IsUnit u then
    ZMod.stdAddChar ((a:ZMod (p^k))*u+(d:ZMod (p^k))*u⁻¹) else 0‖
  ≤ ((k+1:ℕ):ℝ)*Real.sqrt (p^k:ℕ)) →
  ∀ (f g:𝓢(ℝ,ℂ))(R:ℝ)(w:ℝ→ℂ)(l:ℝ),ContDiff ℝ ∞ w→0<l→(∀ z<l,w z=0)→
  ∃ M≥(0:ℝ),∀ (P D A B Z J:ℕ)(σ:ℤ)(a b γ δ X Y:ℝ),
  let d:=D.gcd P
  let r:=P/d
  0<P→IsUnit (σ:ZMod r)→|γ|≤R→|δ|≤R→0<A→0<B→0<X→0<Y→
  (Z:ℝ)≤2*X→(J:ℝ)≤2*Y→Set.Icc (A/X:ℝ) ((A+Z)/X)⊆Set.Icc 1 2→
  Set.Icc (B/Y:ℝ) ((B+J)/Y)⊆Set.Icc 1 2→
  let F(x y:ℝ):=let s:=(A+x)/X;let t:=(B+y)/Y;let z:=γ*s*t-δ
    w z/(z:ℂ)*f (a*s/z)*g (b*t/z)
  let ρ:ℝ:=((∑ u∈range P,((range P).filter (fun v=>Nat.ModEq P (u*v) D)).card:ℕ):ℝ)/P/P
  let E:ℝ:=2*r.divisors.card
  ‖(∑ i∈Ioc 0 Z,∑ j∈Ioc 0 J,(if Int.ModEq P (((A:ℤ)+i)*(B+j)) (σ*D)
    then 1 else 0)*F i j)-(ρ:ℂ)*(∫ x in (0:ℝ)..Z,∫ y in (0:ℝ)..J,F x y)‖≤
  (d.divisors.card:ℝ)^2*(4*(r.divisors.card:ℝ)^2*sqrt r*(1+log r)*(3+2*log r)+
  E*((Z:ℝ)+J)/r+E^2/(r.totient:ℝ)+(r.totient:ℝ)/(r:ℝ)^2*(2*((Z:ℝ)+J)))*M

def H3 : Prop :=
  (∀ p k:ℕ,∀ hp:p.Prime,∀ a d:ℤ,(¬ (p:ℤ)∣a∨¬ (p:ℤ)∣d)→
  letI:NeZero (p^k):=⟨pow_ne_zero _ hp.ne_zero⟩
  ‖∑ u:ZMod (p^k),if IsUnit u then
    ZMod.stdAddChar ((a:ZMod (p^k))*u+(d:ZMod (p^k))*u⁻¹) else 0‖
  ≤ ((k+1:ℕ):ℝ)*Real.sqrt (p^k:ℕ)) →
  (∀ (f g:𝓢(ℝ,ℂ))(R:ℝ)(w:ℝ→ℂ)(l:ℝ),ContDiff ℝ ∞ w→0<l→(∀ z<l,w z=0)→
  ∃ M≥(0:ℝ),∀ (P D A B Z J:ℕ)(σ:ℤ)(a b γ δ X Y:ℝ),
  let d:=D.gcd P
  let r:=P/d
  0<P→IsUnit (σ:ZMod r)→|γ|≤R→|δ|≤R→0<A→0<B→0<X→0<Y→
  (Z:ℝ)≤2*X→(J:ℝ)≤2*Y→Set.Icc (A/X:ℝ) ((A+Z)/X)⊆Set.Icc 1 2→
  Set.Icc (B/Y:ℝ) ((B+J)/Y)⊆Set.Icc 1 2→
  let F(x y:ℝ):=let s:=(A+x)/X;let t:=(B+y)/Y;let z:=γ*s*t-δ
    w z/(z:ℂ)*f (a*s/z)*g (b*t/z)
  let ρ:ℝ:=((∑ u∈range P,((range P).filter (fun v=>Nat.ModEq P (u*v) D)).card:ℕ):ℝ)/P/P
  let E:ℝ:=2*r.divisors.card
  ‖(∑ i∈Ioc 0 Z,∑ j∈Ioc 0 J,(if Int.ModEq P (((A:ℤ)+i)*(B+j)) (σ*D)
    then 1 else 0)*F i j)-(ρ:ℂ)*(∫ x in (0:ℝ)..Z,∫ y in (0:ℝ)..J,F x y)‖≤
  (d.divisors.card:ℝ)^2*(4*(r.divisors.card:ℝ)^2*sqrt r*(1+log r)*(3+2*log r)+
  E*((Z:ℝ)+J)/r+E^2/(r.totient:ℝ)+(r.totient:ℝ)/(r:ℝ)^2*(2*((Z:ℝ)+J)))*M) →
  ∀ n:ℕ,0<n→∀ᶠ x:ℝ in atTop,let E:=(x^(2/(n:ℝ)))^2
 ∀ (L Z:ℕ)(A a:ℤ)(S Q:Finset ℕ)(T F:Finset ℤ)(N R q C W:ℝ)(v:ℤ→ℂ),
 let J:=Ico A (A+Z)
 let B:=4*N*R
 let r:=N/q
 8≤L→1≤Z→ -↑Z≤A→A≤0→S.card≤L→(∀ s∈S,L≤ s∧s≤2*L)→a.natAbs=2→(∀ i∈J,‖v i‖≤1)→v 0=0→0<N→1/2≤R→1≤q→q≤N→16≤B→N≤x→R≤x→E≤L→(L:ℝ)≤x→E^48*Z*r≤L→E^196*Z^2*L*r^2≤B^2→E^96*Z^2*r≤B→C∈Set.Icc (N*R*L) (8*(N*R*L))→W∈Set.Icc 1 r→(∀ t∈T,|(t:ℝ)|≤B)→(∀ d∈Q,d/C∈Set.Icc 1 2)→(∀ f∈F,(f.natAbs:ℝ)∈Set.Icc W (5/4*W))→∀ u:ℕ→ℂ,(∀ s∈S,‖u s‖≤1)→(∑ d∈Q,∑ f∈F,if h:d=0 then 0 else
 letI:NeZero d:=⟨h⟩
 ∑ b∈T,if IsUnit (b:ZMod d) then
 ‖∑ s∈S,∑ i∈J,if s.Coprime a.natAbs∧d.Coprime s then
 conj (u s)*v i*ZMod.stdAddChar ((a:ZMod d)*(i:ZMod d)*(f:ZMod d)*((b:ZMod d)*(s:ZMod d))⁻¹) else 0‖^2
 else 0)≤((E^9)⁻¹)^2*(N^2*R^2*L^3)

def H4 : Prop :=
  (∀ p k:ℕ,∀ hp:p.Prime,∀ a d:ℤ,(¬ (p:ℤ)∣a∨¬ (p:ℤ)∣d)→
  letI:NeZero (p^k):=⟨pow_ne_zero _ hp.ne_zero⟩
  ‖∑ u:ZMod (p^k),if IsUnit u then
    ZMod.stdAddChar ((a:ZMod (p^k))*u+(d:ZMod (p^k))*u⁻¹) else 0‖
  ≤ ((k+1:ℕ):ℝ)*Real.sqrt (p^k:ℕ)) →
  (∀ (f g:𝓢(ℝ,ℂ))(R:ℝ)(w:ℝ→ℂ)(l:ℝ),ContDiff ℝ ∞ w→0<l→(∀ z<l,w z=0)→
  ∃ M≥(0:ℝ),∀ (P D A B Z J:ℕ)(σ:ℤ)(a b γ δ X Y:ℝ),
  let d:=D.gcd P
  let r:=P/d
  0<P→IsUnit (σ:ZMod r)→|γ|≤R→|δ|≤R→0<A→0<B→0<X→0<Y→
  (Z:ℝ)≤2*X→(J:ℝ)≤2*Y→Set.Icc (A/X:ℝ) ((A+Z)/X)⊆Set.Icc 1 2→
  Set.Icc (B/Y:ℝ) ((B+J)/Y)⊆Set.Icc 1 2→
  let F(x y:ℝ):=let s:=(A+x)/X;let t:=(B+y)/Y;let z:=γ*s*t-δ
    w z/(z:ℂ)*f (a*s/z)*g (b*t/z)
  let ρ:ℝ:=((∑ u∈range P,((range P).filter (fun v=>Nat.ModEq P (u*v) D)).card:ℕ):ℝ)/P/P
  let E:ℝ:=2*r.divisors.card
  ‖(∑ i∈Ioc 0 Z,∑ j∈Ioc 0 J,(if Int.ModEq P (((A:ℤ)+i)*(B+j)) (σ*D)
    then 1 else 0)*F i j)-(ρ:ℂ)*(∫ x in (0:ℝ)..Z,∫ y in (0:ℝ)..J,F x y)‖≤
  (d.divisors.card:ℝ)^2*(4*(r.divisors.card:ℝ)^2*sqrt r*(1+log r)*(3+2*log r)+
  E*((Z:ℝ)+J)/r+E^2/(r.totient:ℝ)+(r.totient:ℝ)/(r:ℝ)^2*(2*((Z:ℝ)+J)))*M) →
  ∀ n:ℕ,0<n→∀ ψ:ℝ→ℂ,ContDiff ℝ ∞ ψ→ψ 0=0→(∀ y,‖ψ y‖≤1)→(∀ y,2< |y|→ψ y=0)→∀ᶠ x:ℝ in atTop,let D:=x^(2/(n:ℝ));let E:=D^2
 ∀ (L Z:ℕ)(A a:ℤ)(S Q:Finset ℕ)(T F:Finset ℤ)(N R q H θ C W:ℝ),
 let J:=Ico A (A+Z)
 let Y(i:ℤ):=ψ (i/H)
 let B:=4*N*R
 let r:=N/q
 8≤L→1≤Z→ -↑Z≤A→A≤0→S.card≤L→(∀ s∈S,L≤ s∧s≤2*L)→a.natAbs=2→0<H→(Z:ℝ)/H≤6→(∀ i∉J,Y i=0)→(|θ-round θ| *Z)^2≤D→0<N→1/2≤R→1≤q→q≤N→16≤B→N≤x→R≤x→E≤L→(L:ℝ)≤x→E^48*Z*r≤L→E^196*Z^2*L*r^2≤B^2→E^197*Z^2*r^9≤L*B^2→E^781*Z^8*L^3*r^13≤B^8→C∈Set.Icc (N*R*L) (8*(N*R*L))→W∈Set.Icc 1 r→(∀ t∈T,|(t:ℝ)|≤B)→(∀ d∈Q,d/C∈Set.Icc 1 2)→(∀ f∈F,(f.natAbs:ℝ)∈Set.Icc W (5/4*W))→∀ u:ℕ→ℂ,(∀ s∈S,‖u s‖≤1)→(∑ d∈Q,∑ f∈F,if h:d=0 then 0 else
 letI:NeZero d:=⟨h⟩
 ∑ b∈T,if IsUnit (b:ZMod d) then
 ‖∑ s∈S,∑ i∈J,if s.Coprime a.natAbs∧d.Coprime s then
 conj (u s)*(Y i*fourierChar (θ*i))*ZMod.stdAddChar ((a:ZMod d)*(i:ZMod d)*(f:ZMod d)*((b:ZMod d)*(s:ZMod d))⁻¹) else 0‖^2
 else 0)≤((E^9)⁻¹)^2*(N^2*R^2*L^3)

section
set_option maxHeartbeats 1600000 in
private theorem fourthMomentCrossover
    {x E c w L Z B r : ℝ}
    (hx : 0 < x) (he : 0 < E) (hc : 0 < c) (hw : 0 < w)
    (hL : 0 < L) (hI : 0 < Z) (_hB : 0 < B) (hr : 0 < r)
    (hwidth : w ≤ B * L) (hcut : Z*r*x ≤ c*w^2)
    (hdiag : E^48*c*w^2 ≤ x*L) (hstep : E^196*c^2*w^2*L^3 ≤ x^2)
    (hshort : E^197*(E^96)^7*c^16*w^23*L^8 ≤ x^16)
    (hradial : E^781*(E^96)^5*c^18*w^23*L^16 ≤ x^18) :
    E^48*Z*r ≤ L ∧ E^196*Z^2*L*r^2 ≤ B^2 ∧
      (E^96*Z^2*r ≤ B ∨ (E^197*Z^2*r^9 ≤ L*B^2 ∧ E^781*Z^8*L^3*r^13 ≤ B^8)) := by
  constructor
  · apply le_of_mul_le_mul_right _ hx
    calc
      _ = E^48*(Z*r*x) := by ring
      _ ≤ E^48*(c*w^2) := mul_le_mul_of_nonneg_left hcut (by positivity)
      _ = E^48*c*w^2 := by ring
      _ ≤ _ := hdiag.trans_eq (mul_comm _ _)
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < x^2*L^2 by positivity)
    calc
      _ = E^196*(Z*r*x)^2*L^3 := by ring
      _ ≤ E^196*(c*w^2)^2*L^3 := by gcongr
      _ = (E^196*c^2*w^2*L^3)*w^2 := by ring
      _ ≤ x^2*(B*L)^2 := mul_le_mul hstep
        (pow_le_pow_left₀ hw.le hwidth 2) (sq_nonneg _) (by positivity)
      _ = _ := by ring
  rcases le_total (E^96*Z^2*r) B with h | h
  · exact Or.inl h
  right
  have hcomplement : r*x^2 ≤ E^96*c^2*w^3*L := by
    apply le_of_mul_le_mul_left _ hw
    calc
      _ ≤ (B*L)*(r*x^2) := mul_le_mul_of_nonneg_right hwidth (by positivity)
      _ ≤ (E^96*Z^2*r*L)*(r*x^2) := by gcongr
      _ = E^96*L*(Z*r*x)^2 := by ring
      _ ≤ E^96*L*(c*w^2)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hcut 2) (by positivity)
      _ = _ := by ring
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < x^16*L by positivity)
    calc
      _ = E^197*(Z*r*x)^2*(r*x^2)^7*L := by ring
      _ ≤ E^197*(c*w^2)^2*(E^96*c^2*w^3*L)^7*L := by gcongr
      _ = (E^197*(E^96)^7*c^16*w^23*L^8)*w^2 := by ring
      _ ≤ x^16*(B*L)^2 := mul_le_mul hshort (pow_le_pow_left₀ hw.le hwidth 2)
        (sq_nonneg _) (by positivity)
      _ = _ := by ring
  · apply le_of_mul_le_mul_right _ (show 0 < x^18*L^8 by positivity)
    calc
      _ = E^781*(Z*r*x)^8*(r*x^2)^5*L^11 := by ring
      _ ≤ E^781*(c*w^2)^8*(E^96*c^2*w^3*L)^5*L^11 := by gcongr
      _ = (E^781*(E^96)^5*c^18*w^23*L^16)*w^8 := by ring
      _ ≤ x^18*(B*L)^8 := mul_le_mul hradial (pow_le_pow_left₀ hw.le hwidth 8)
        (by positivity) (by positivity)
      _ = _ := by ring

set_option maxRecDepth 4500 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1.H1 := by
  intro hWeil hArea hd hb n hn ψ hψ hz hψnorm hψsupport
  filter_upwards [hd hWeil (hArea hWeil) n hn,hb hWeil (hArea hWeil) n hn ψ hψ hz hψnorm hψsupport,eventually_gt_atTop (0:ℝ)]
    with x hd hb hx
  intro D E L Z A a S Q T F N R q H θ c w C W J Y B r
  intro hL hI hA hA' hS hS' ha hH hH' hY hθ hN hR hq hqN hB hNx hRx hE hLx
  intro hc hw hwidth hcut hdiag hstep hshort hradial hC hW hT hQ hF u hu
  have hLpos : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hIpos : (0:ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hEpos : 0 < E := by
    dsimp [E,D]
    positivity
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num : (0:ℝ) < 16) hB
  have hrpos : 0 < r := div_pos hN (zero_lt_one.trans_le hq)
  obtain ⟨h₁,h₂,hh | ⟨h₃,h₄⟩⟩ :=
    fourthMomentCrossover hx hEpos hc hw hLpos hIpos hBpos hrpos hwidth hcut
      hdiag hstep hshort hradial
  · let v (i : ℤ) : ℂ := Y i * fourierChar (θ*i)
    have hnorm (i : ℤ) (_ : i ∈ J) : ‖v i‖ ≤ 1 := by
      have hcircle : ‖(fourierChar (θ*i) : ℂ)‖ = 1 := Circle.norm_coe _
      simpa only [v,norm_mul,hcircle,mul_one] using hψnorm (i/H)
    have hv0 : v 0 = 0 := by simp [v,Y,hz]
    exact hd L Z A a S Q T F N R q C W v hL hI hA hA' hS hS' ha hnorm hv0
      hN hR hq hqN hB hNx hRx hE hLx h₁ h₂ hh hC hW hT hQ hF u hu
  · exact hb L Z A a S Q T F N R q H θ C W hL hI hA hA' hS hS' ha hH hH' hY hθ
      hN hR hq hqN hB hNx hRx hE hLx h₁ h₂ h₃ h₄ hC hW hT hQ hF u hu
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1
