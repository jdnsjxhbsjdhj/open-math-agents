import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-! Separate the finite completion from the nonzero Kloosterman contribution. -/
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ n:ℕ,0<n→∃ r:ℕ,∀ᶠ x:ℝ in atTop,let E:=(x^(2/(n:ℝ)))^2
 ∀ (L Z:ℕ)(A a:ℤ)(S:Finset ℕ)(B C W:ℝ)(u:ℕ→ℂ)(v:ℤ→ℂ),
 let J:=Ico A (A+Z)
 8≤L→1≤Z→ -↑Z≤A→A≤0→S.card≤L→(∀ s∈S,L≤ s∧s≤2*L)→a.natAbs=2→
 16≤B→B≤4*x^2→E≤L→(L:ℝ)≤x→E^48*Z*W≤L→E^196*Z^2*L*W^2≤B^2→E^96*Z^2*W≤B→
 C∈Set.Icc (B*L/4) (2*B*L)→1≤W→(∀ s∈S,‖u s‖≤1)→(∀ i∈J,‖v i‖≤1)→v 0=0→
 let R:=⌊C/(64*((r:ℝ)+1)*B)⌋₊
 let P:=⌊5/4*W⌋₊
 let F:=(Icc (-(P:ℤ)) (P:ℤ)).filter (fun f=>W≤(f.natAbs:ℝ))
 let Q:=Icc ⌈C/2⌉₊ ⌊4*C⌋₊
 let g(x:ℝ):=smoothTransition (2*x-1)*smoothTransition ((4-x)/2)/4
 let β:ℕ→ℤ→ℂ:=Nat.rec (fun k=>if k=0 then (R:ℂ) else 0)
  (fun _ v k=>(R:ℂ)⁻¹^2*∑ i∈range R,∑ j∈range R,v (k-((i:ℤ)-j)))
 let K:=(Icc (-(((r+1)*R:ℕ):ℤ)) (((r+1)*R:ℕ):ℤ)).erase 0
 let d(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ):ℤ:=p.2.1.1*p.1.1-p.2.1.2*p.1.2
 let U:=((S×ˢS)×ˢ((J×ˢJ)×ˢ({1}:Finset ℤ))).filter (fun p=>
  (p.1.1*p.1.2).Coprime a.natAbs∧d p≠0)
 let k(c q:ℕ)(t h d:ℤ):ℂ:=if hc:c=0 then 0 else letI:NeZero c:=⟨hc⟩
 ∑ x:ZMod c,if IsUnit x then
  ZMod.stdAddChar ((t:ZMod c)*(h:ZMod c)*(q:ZMod c)⁻¹*x+(d:ZMod c)*x⁻¹) else 0
 let U₀:ℂ:=∑ f∈F,((C/R/C:ℝ):ℂ)*∑ p∈U,∑ h∈K,
  (u p.1.1*conj (u p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*
  ∑ c∈Q,if c.Coprime (p.1.1*p.1.2) then
   β (r+1) h*(g ((c:ℝ)/C):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (f*a*d p) else 0
 ‖U₀‖≤E^20*B^2*L^3*(E^48)⁻¹

def H2 : Prop :=
  ∀ n:ℕ,0<n→∀ r:ℕ,∀ᶠ x:ℝ in atTop,let E:=(x^(2/(n:ℝ)))^2
 ∀ (L Z:ℕ)(A a:ℤ)(S:Finset ℕ)(B C W:ℝ)(u:ℕ→ℂ)(v:ℤ→ℂ),
 let J:=Ico A (A+Z)
 8≤L→1≤Z→ -↑Z≤A→A≤0→S.card≤L→(∀ s∈S,L≤ s∧s≤2*L)→a.natAbs=2→
 16≤B→B≤4*x^2→E≤L→(L:ℝ)≤x→E^48*Z*W≤L→E^196*Z^2*L*W^2≤B^2→E^96*Z^2*W≤B→
 C∈Set.Icc (B*L/4) (2*B*L)→1≤W→(∀ s∈S,‖u s‖≤1)→(∀ i∈J,‖v i‖≤1)→v 0=0→
 let R:=⌊C/(64*((r:ℝ)+1)*B)⌋₊
 let P:=⌊5/4*W⌋₊
 let F:=(Icc (-(P:ℤ)) (P:ℤ)).filter (fun f=>W≤(f.natAbs:ℝ))
 let Q:=Icc ⌈C/2⌉₊ ⌊4*C⌋₊
 let g(x:ℝ):=smoothTransition (2*x-1)*smoothTransition ((4-x)/2)/4
 let β:ℕ→ℤ→ℂ:=Nat.rec (fun k=>if k=0 then (R:ℂ) else 0)
  (fun _ v k=>(R:ℂ)⁻¹^2*∑ i∈range R,∑ j∈range R,v (k-((i:ℤ)-j)))
 let K:=(Icc (-(((r+1)*R:ℕ):ℤ)) (((r+1)*R:ℕ):ℤ)).erase 0
 let d(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ):ℤ:=p.2.1.1*p.1.1-p.2.1.2*p.1.2
 let U:=((S×ˢS)×ˢ((J×ˢJ)×ˢ({1}:Finset ℤ))).filter (fun p=>
  (p.1.1*p.1.2).Coprime a.natAbs∧d p≠0)
 let k(c q:ℕ)(t h d:ℤ):ℂ:=if hc:c=0 then 0 else letI:NeZero c:=⟨hc⟩
 ∑ x:ZMod c,if IsUnit x then
  ZMod.stdAddChar ((t:ZMod c)*(h:ZMod c)*(q:ZMod c)⁻¹*x+(d:ZMod c)*x⁻¹) else 0
 let U₀:ℂ:=∑ f∈F,((C/R/C:ℝ):ℂ)*∑ p∈U,∑ h∈K,
  (u p.1.1*conj (u p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*
  ∑ c∈Q,if c.Coprime (p.1.1*p.1.2) then
   β (r+1) h*(g ((c:ℝ)/C):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (f*a*d p) else 0
 ‖U₀‖≤E^20*B^2*L^3*(E^48)⁻¹→
 ∀ (T F₀:Finset ℤ)(Q₀:Finset ℕ),(∀ t∈T,|(t:ℝ)|≤B)→
 (∀ c∈Q₀,c/C∈Set.Icc 1 2)→(∀ f∈F₀,(f.natAbs:ℝ)∈Set.Icc W (5/4*W))→
 let V(f:ℤ)(c:ℕ):ℝ:=if h:c=0 then 0 else letI:NeZero c:=⟨h⟩
 ∑ b∈T,if IsUnit (b:ZMod c) then
  ‖∑ s∈S,∑ i∈J,if s.Coprime a.natAbs∧c.Coprime s then
   conj (u s)*v i*ZMod.stdAddChar ((a:ZMod c)*(i:ZMod c)*(f:ZMod c)*((b:ZMod c)*(s:ZMod c))⁻¹)
   else 0‖^2 else 0
 (∑ c∈Q₀,∑ f∈F₀,V f c)≤((E^9)⁻¹)^2*(B^2*L^3)/32

section
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro centered finish _ n hn
  obtain ⟨r,hh⟩ := centered n hn
  filter_upwards [hh,finish n hn r] with x hc ht
  intro E L Z A a S Q T F N R q C W v J B s
  intro hL hZ hA hA' hS hS' ha hv hv₀ hN hR hq hqN hB hnX hrX hE hLX hD hE' hD'
  intro hC hW hT hQ hF P K d u hu
  have hW₀ := zero_lt_one.trans_le hW.1
  have hR₀ : 0 < R := by linarith only [hR]
  have hb : B ≤ 4*x^2 := by
    dsimp only [B]
    have hx := hN.trans_le hnX
    nlinarith only [mul_le_mul hnX hrX hR₀.le hx.le]
  have h₁ : E^48*Z*W ≤ L := (mul_le_mul_of_nonneg_left hW.2 (by positivity)).trans hD
  have h₂ : E^196*Z^2*L*W^2 ≤ B^2 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hW₀.le hW.2 2) (by positivity)).trans hE'
  have h₃ : E^96*Z^2*W ≤ B := (mul_le_mul_of_nonneg_left hW.2 (by positivity)).trans hD'
  have hC' : C ∈ Set.Icc (B*L/4) (2*B*L) := by
    refine ⟨?_,?_⟩
    · exact (show B*L/4=N*R*L by dsimp only [B];ring).le.trans hC.1
    · exact hC.2.trans_eq (by dsimp only [B];ring)
  have hcenter := hc L Z A a S B C W u v hL hZ hA hA' hS hS' ha hB hb hE hLX h₁ h₂ h₃ hC' hW.1 hu hv hv₀
  have hmoment := ht L Z A a S B C W u v hL hZ hA hA' hS hS' ha hB hb hE hLX h₁ h₂ h₃ hC' hW.1 hu hv hv₀
    hcenter T F Q hT hQ hF
  have hd : 0 ≤ d := by
    have hK : 0 ≤ K := by
      unfold K
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
    unfold d
    positivity
  exact ((sub_le_self _ hd).trans hmoment).trans_eq (by dsimp only [B]; ring)
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
