import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-! Add the estimates on the smooth nonzero Fourier shelves. -/
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1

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
 let G(f:ℤ)(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ)(h:ℤ):ℂ:=((C/R/C:ℝ):ℂ)*
  ((u p.1.1*conj (u p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*
  ∑ c∈Q,if c.Coprime (p.1.1*p.1.2) then
   β (r+1) h*(g ((c:ℝ)/C):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (f*a*d p) else 0)
 let b(i:ℕ)(h:ℤ):ℂ:=let z:ℝ:=h.natAbs/(5/4:ℝ)^i;
  (smoothTransition (5*z-4)-smoothTransition (5*(z/(5/4))-4):ℝ)
 ∀ i:ℕ,4/5*(5/4:ℝ)^i<((r+1)*R:ℕ)→
 ‖∑ f∈F,∑ p∈U,∑ h∈K,G f p h*b i h‖≤E^17*B^2*L^3*(E^48)⁻¹

def H2 : Prop :=
  ∀ n:ℕ,0<n→∀ᶠ x:ℝ in atTop,let E:=(x^(2/(n:ℝ)))^2
 ∀ {P Q:Type}(S:Finset P)(T:Finset Q)(A:P→Q→ℤ→ℂ)(M:ℕ)(D:ℝ),
 let K:=(Icc (-(M:ℤ)) (M:ℤ)).erase 0
 let b(i:ℕ)(h:ℤ):ℂ:=let z:ℝ:=h.natAbs/(5/4:ℝ)^i;
  (smoothTransition (5*z-4)-smoothTransition (5*(z/(5/4))-4):ℝ)
 (M:ℝ)≤x→0≤D→
 (∀ i:ℕ,4/5*(5/4:ℝ)^i<M→‖∑ f∈S,∑ p∈T,∑ h∈K,A f p h*b i h‖≤D)→
 ‖∑ f∈S,∑ p∈T,∑ h∈K,A f p h‖≤E^2*D

section
set_option maxHeartbeats 2300000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro hShelf hSum n hn
  obtain ⟨r,hr⟩ := hShelf n hn
  refine ⟨r,?_⟩
  filter_upwards [hr,hSum n hn,eventually_ge_atTop (1:ℝ)] with x hr hSum hx
  intro E L Z A a S B C W u v J hL hZ hA hA' hS hS' ha hB hBX hE hLX hD hstep hcut hC hW hu hv hv₀
  intro R P F Q g β K d U k U₀
  have hb : 0 < B := (by norm_num : (0:ℝ)<16).trans_le hB
  have hL₀ : 0 ≤ (L:ℝ) := Nat.cast_nonneg L
  have hc : 0 ≤ C := (div_nonneg (mul_nonneg hb.le hL₀) (by norm_num)).trans hC.1
  have hj : 0 < (r:ℝ)+1 := by positivity
  have hR : (R:ℝ) ≤ C/(64*((r:ℝ)+1)*B) := Nat.floor_le (by positivity)
  have hM : (((r+1)*R:ℕ):ℝ)≤x := by
    push_cast
    calc
      _ ≤ ((r:ℝ)+1)*(C/(64*((r:ℝ)+1)*B)) := mul_le_mul_of_nonneg_left hR hj.le
      _ = C/(64*B) := by field_simp [hb.ne',hj.ne'] <;> ring
      _ ≤ (2*B*L)/(64*B) := div_le_div_of_nonneg_right hC.2 (by positivity)
      _ = (L:ℝ)/32 := by field_simp [hb.ne'] <;> ring
      _ ≤ L := by linarith only [hL₀]
      _ ≤ x := hLX
  have hs := hr L Z A a S B C W u v hL hZ hA hA' hS hS' ha hB hBX hE hLX hD hstep hcut hC hW hu hv hv₀
  let G (f:ℤ)(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ)(h:ℤ):ℂ:=((C/R/C:ℝ):ℂ)*
    ((u p.1.1*conj (u p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*
    ∑ c∈Q,if c.Coprime (p.1.1*p.1.2) then
     β (r+1) h*(g ((c:ℝ)/C):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (f*a*d p) else 0)
  have h := hSum F U G ((r+1)*R) (E^17*B^2*(L:ℝ)^3*(E^48)⁻¹) hM (by positivity) hs
  have hEq : U₀ = ∑ f∈F,∑ p∈U,∑ h∈K,G f p h := by
    unfold U₀
    refine sum_congr rfl fun f _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
  rw [hEq]
  refine h.trans ?_
  have he : 1 ≤ E := one_le_pow₀ (one_le_rpow hx (by positivity))
  have hpow : E^19 ≤ E^20 := pow_le_pow_right₀ he (by decide)
  calc
    _ = E^19*B^2*(L:ℝ)^3*(E^48)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (sq_nonneg B)) (by positivity)) (by positivity)
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
