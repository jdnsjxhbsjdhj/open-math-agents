import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-! Separate the completion on the padded box from the original rectangle. -/
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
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
 ∀ T:Finset ℤ,(∀ t∈T,|(t:ℝ)|≤B)→
 let V(f:ℤ)(c:ℕ):ℝ:=if h:c=0 then 0 else letI:NeZero c:=⟨h⟩
 ∑ b∈T,if IsUnit (b:ZMod c) then
  ‖∑ s∈S,∑ i∈J,if s.Coprime a.natAbs∧c.Coprime s then
   conj (u s)*v i*ZMod.stdAddChar ((a:ZMod c)*(i:ZMod c)*(f:ZMod c)*((b:ZMod c)*(s:ZMod c))⁻¹)
   else 0‖^2 else 0
 (∑ f∈F,∑ c∈Q,g (c/C)*V f c)≤(4:ℝ)^(r+1)*(E^3*B^2*L^3*(E^48)⁻¹+‖U₀‖)

def H2 : Prop :=
  ∀ (C W:ℝ)(Q₀:Finset ℕ)(F₀:Finset ℤ)(V:ℤ→ℕ→ℝ),0<C→0<W→
 (∀ c∈Q₀,c/C∈Set.Icc 1 2)→(∀ f∈F₀,(f.natAbs:ℝ)∈Set.Icc W (5/4*W))→(∀ f c,0≤V f c)→
 let P:=⌊5/4*W⌋₊
 let F:=(Icc (-(P:ℤ)) (P:ℤ)).filter (fun f=>W≤(f.natAbs:ℝ))
 let Q:=Icc ⌈C/2⌉₊ ⌊4*C⌋₊
 let g(x:ℝ):=smoothTransition (2*x-1)*smoothTransition ((4-x)/2)/4
 (∑ c∈Q₀,∑ f∈F₀,V f c)≤4*(∑ f∈F,∑ c∈Q,g (c/C)*V f c)

section
set_option maxHeartbeats 2600000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro hSweep hPad n hn r
  let M : ℝ := max 256 ((4:ℝ)^(r+1))
  have hM : ∀ᶠ x:ℝ in atTop, M ≤ x^(2/(n:ℝ)) :=
    (tendsto_rpow_atTop (show 0<2/(n:ℝ) by positivity)).eventually_ge_atTop M
  filter_upwards [hSweep n hn r,hM] with x hs hM
  intro E L Z A a S B C W u v J hL hZ hA hA' hS hS' ha hB hBX hE hLX hD hstep hcut hC hW hu hv hv₀
  intro R P F Q g β K d U k U₀ hU T F₀ Q₀ hT hQ hF V
  have hbase : (256:ℝ) ≤ x^(2/(n:ℝ)) := (le_max_left _ _).trans hM
  have hX : 1 ≤ x^(2/(n:ℝ)) := (by norm_num : (1:ℝ)≤256).trans hbase
  have hxe : x^(2/(n:ℝ)) ≤ E := le_self_pow₀ hX (by decide)
  have he : 1 ≤ E := hX.trans hxe
  have h256 : (256:ℝ) ≤ E := hbase.trans hxe
  have h4 : (4:ℝ)^(r+1) ≤ E := (le_max_right _ _).trans (hM.trans hxe)
  have hb : 0 < B := (by norm_num : (0:ℝ)<16).trans_le hB
  have hl : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hc : 0 < C := (div_pos (mul_pos hb hl) (by norm_num)).trans_le hC.1
  have hV (f : ℤ) (c : ℕ) : 0 ≤ V f c := by
    unfold V
    split
    · exact le_rfl
    · exact sum_nonneg fun _ _ => by split <;> positivity
  have hp := hPad C W Q₀ F₀ V hc (zero_lt_one.trans_le hW) hQ hF hV
  have h₁ := hs L Z A a S B C W u v hL hZ hA hA' hS hS' ha hB hBX hE hLX hD hstep hcut hC hW hu hv hv₀ T hT
  refine hp.trans ((mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤4)).trans ?_)
  let invoice : ℝ := B^2*(L:ℝ)^3*(E^48)⁻¹
  have hZ₀ : 0 ≤ invoice := by unfold invoice; positivity
  have hU' : ‖U₀‖ ≤ E^20*invoice := hU.trans_eq (by unfold invoice; ring)
  have hEpow : E^3 ≤ E^20 := pow_le_pow_right₀ he (by decide)
  have hb' : 0 ≤ E^3*invoice + E^20*invoice := by positivity
  have hPay : 4*(4:ℝ)^(r+1)*(E^3*invoice+E^20*invoice) ≤ (E^30/32)*invoice := by
    calc
      _ ≤ 4*E*(E^20*invoice+E^20*invoice) := mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num))
        (add_le_add (mul_le_mul_of_nonneg_right hEpow hZ₀) le_rfl) hb' (by positivity)
      _ = (8*E^21)*invoice := by ring
      _ ≤ (E^30/32)*invoice := by
        refine mul_le_mul_of_nonneg_right ((le_div_iff₀ (by norm_num : (0:ℝ)<32)).mpr ?_) hZ₀
        calc
          _ = E^21*256 := by ring
          _ ≤ E^21*E^9 := mul_le_mul_of_nonneg_left (h256.trans (le_self_pow₀ he (by decide))) (by positivity)
          _ = E^30 := by ring
  calc
    _ = 4*(4:ℝ)^(r+1)*(E^3*invoice+‖U₀‖) := by unfold invoice; ring
    _ ≤ 4*(4:ℝ)^(r+1)*(E^3*invoice+E^20*invoice) := by
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hU') (by positivity)
    _ ≤ _ := hPay
    _ = _ := by unfold invoice; field_simp [(zero_lt_one.trans_le he).ne'] <;> ring
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
