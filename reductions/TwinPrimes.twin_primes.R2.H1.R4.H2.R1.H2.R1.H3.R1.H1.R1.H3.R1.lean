import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/- Separate coincident rational frequencies from the remaining signed contribution. -/
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ n:ℕ,0<n→∀ᶠ x:ℝ in atTop,let E:=(x^(2/(n:ℝ)))^2
 ∀ (L Z:ℕ)(A a:ℤ)(S Q:Finset ℕ)(T F:Finset ℤ)(N R q C W:ℝ),
 let J:=Ico A (A+Z)
 let B:=4*N*R
 let r:=N/q
 8≤L→1≤Z→ -↑Z≤A→A≤0→S.card≤L→(∀ s∈S,L≤ s∧s≤2*L)→a.natAbs=2→0<N→1/2≤R→1≤q→q≤N→16≤B→N≤x→R≤x→E≤L→(L:ℝ)≤x→E^48*Z*r≤L→E^196*Z^2*L*r^2≤B^2→C∈Set.Icc (N*R*L) (8*(N*R*L))→W∈Set.Icc 1 r→(∀ t∈T,|(t:ℝ)|≤B)→(∀ d∈Q,d/C∈Set.Icc 1 2)→(∀ f∈F,(f.natAbs:ℝ)∈Set.Icc W (5/4*W))→let P:=S ×ˢ (J.erase 0)
  let K:ℝ:=∑ p∈P,∑ v∈P,if p.2*(p.1:ℤ)=v.2*(v.1:ℤ) then 1 else 0
  let d:=K*Q.card*T.card*F.card
  d≤((E^9)⁻¹)^2*(N^2*R^2*L^3)/2

def H2 : Prop :=
  (∀ p k:ℕ,∀ hp:p.Prime,∀ a d:ℤ,(¬ (p:ℤ)∣a∨¬ (p:ℤ)∣d)→
  letI:NeZero (p^k):=⟨pow_ne_zero _ hp.ne_zero⟩
  ‖∑ u:ZMod (p^k),if IsUnit u then
    ZMod.stdAddChar ((a:ZMod (p^k))*u+(d:ZMod (p^k))*u⁻¹) else 0‖
  ≤ ((k+1:ℕ):ℝ)*Real.sqrt (p^k:ℕ)) →
  ∀ n:ℕ,0<n→∀ᶠ x:ℝ in atTop,let E:=(x^(2/(n:ℝ)))^2
 ∀ (L Z:ℕ)(A a:ℤ)(S Q:Finset ℕ)(T F:Finset ℤ)(N R q C W:ℝ)(v:ℤ→ℂ),
 let J:=Ico A (A+Z)
 let B:=4*N*R
 let r:=N/q
 8≤L→1≤Z→ -↑Z≤A→A≤0→S.card≤L→(∀ s∈S,L≤ s∧s≤2*L)→a.natAbs=2→(∀ i∈J,‖v i‖≤1)→v 0=0→0<N→1/2≤R→1≤q→q≤N→16≤B→N≤x→R≤x→E≤L→(L:ℝ)≤x→E^48*Z*r≤L→E^196*Z^2*L*r^2≤B^2→E^96*Z^2*r≤B→C∈Set.Icc (N*R*L) (8*(N*R*L))→W∈Set.Icc 1 r→(∀ t∈T,|(t:ℝ)|≤B)→(∀ d∈Q,d/C∈Set.Icc 1 2)→(∀ f∈F,(f.natAbs:ℝ)∈Set.Icc W (5/4*W))→let P:=S ×ˢ (J.erase 0)
  let K:ℝ:=∑ p∈P,∑ v∈P,if p.2*(p.1:ℤ)=v.2*(v.1:ℤ) then 1 else 0
  let d:=K*Q.card*T.card*F.card
  ∀ u:ℕ→ℂ,(∀ s∈S,‖u s‖≤1)→(∑ d∈Q,∑ f∈F,if h:d=0 then 0 else
 letI:NeZero d:=⟨h⟩
 ∑ b∈T,if IsUnit (b:ZMod d) then
 ‖∑ s∈S,∑ i∈J,if s.Coprime a.natAbs∧d.Coprime s then
 conj (u s)*v i*ZMod.stdAddChar ((a:ZMod d)*(i:ZMod d)*(f:ZMod d)*((b:ZMod d)*(s:ZMod d))⁻¹) else 0‖^2
 else 0)-d≤((E^9)⁻¹)^2*(N^2*R^2*L^3)/2

section
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro hd ho hW _ n hn
  filter_upwards [hd n hn,ho hW n hn] with x hd ho
  intro E L Z A a S Q T F N R q C W v J B r
  intro hL hZ hA hA' hS hS' ha hv hv₀ hN hR hq hqN hB hNx hRx hE hLx hp hpow hcut
    hC hW' hT hQ hF u hu
  have h₁ := hd L Z A a S Q T F N R q C W hL hZ hA hA' hS hS' ha hN hR hq hqN
    hB hNx hRx hE hLx hp hpow hC hW' hT hQ hF
  have h₂ := ho L Z A a S Q T F N R q C W v hL hZ hA hA' hS hS' ha hv hv₀ hN hR hq hqN
    hB hNx hRx hE hLx hp hpow hcut hC hW' hT hQ hF u hu
  dsimp only at h₁ h₂ ⊢
  linarith only [h₁,h₂]
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
