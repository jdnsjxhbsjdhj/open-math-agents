import OMAReductions.R_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1_H2_R1

-- Step Arxiv.2501.03234.conjecture_4_3.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Arxiv.2501.03234.conjecture_4_3.R1.H2.R1.H2.R1
-- Credit: @istamenkovic

/-
First six odd moduli in the cotangent reciprocity reduction by @bigdegenenergy.
The main-term estimate through SixCot.leading is adapted from the prior
R1.H2.R1.H1 proof on upstream main (the estimate is also in PR #368134).
Source: https://github.com/lefttosolve2/open-math-agents/blob/10984c100c4c5b0917debb09511271a926b6e879/proofs/Arxiv.2501.03234.conjecture_4_3.R1.H2.R1.H1.lean

For the new estimate, compare each negative tangent to the reciprocal of its
angular distance to the pole. For each odd modulus the possible distances
are permuted by multiplication by a unit up to sign. Bound the resulting
six weighted odd harmonic sums by 4/3.
-/

namespace OMA.Proof_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1_H1

open Finset

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt f (-Real.sin t + t) t := by
    intro t
    have h1 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hdiv : HasDerivAt (fun u : ℝ => u ^ 2 / 2) (2 * t / 2) t := hsq.div_const 2
    have hsub : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (0 - 2 * t / 2) t :=
      (hasDerivAt_const t (1 : ℝ)).sub hdiv
    have htot : HasDerivAt f (-Real.sin t - (0 - 2 * t / 2)) t := h1.sub hsub
    have hsimp : -Real.sin t - (0 - 2 * t / 2) = -Real.sin t + t := by ring
    rwa [hsimp] at htot
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      have hsin : Real.sin t ≤ t := Real.sin_le ht.le
      linarith
  have h0 : f 0 ≤ f x := hmono (le_rfl : (0 : ℝ) ≤ 0) hx hx
  dsimp only [f] at h0
  norm_num at h0
  linarith

private lemma cot_ge_inv_sub_half {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) :
    1 / x - x / 2 ≤ Real.cot x := by
  rw [Real.cot_eq_cos_div_sin]
  have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin x < x := Real.sin_lt hx0
  have hcos_ge : 1 - x ^ 2 / 2 ≤ Real.cos x := one_sub_sq_div_two_le_cos hx0.le
  have hcos_nonneg : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hxpi.le⟩
  have hrewrite : 1 / x - x / 2 = (1 - x ^ 2 / 2) / x := by field_simp
  rw [hrewrite]
  by_cases hnum : 0 ≤ 1 - x ^ 2 / 2
  · calc (1 - x ^ 2 / 2) / x
        ≤ (1 - x ^ 2 / 2) / Real.sin x :=
          div_le_div_of_nonneg_left hnum hsin_pos hsin_lt.le
      _ ≤ Real.cos x / Real.sin x :=
          div_le_div_of_nonneg_right hcos_ge hsin_pos.le
  · push Not at hnum
    have hneg : (1 - x ^ 2 / 2) / x ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum.le hx0.le
    have hpos : 0 ≤ Real.cos x / Real.sin x := div_nonneg hcos_nonneg hsin_pos.le
    linarith

private lemma odd_harmonic_lower (M : ℕ) (hM : 1 ≤ M) :
    1 + (1 / 2 : ℝ) * Real.log (((2 * M + 1 : ℕ) : ℝ) / 3) ≤
      ∑ s ∈ range M, (1 : ℝ) / ((2 * s + 1 : ℕ) : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_range_succ]
    have hpos1 : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    have hpos3 : (0 : ℝ) < ((2 * (m + 1) + 1 : ℕ) : ℝ) := by positivity
    have hlog_step :
        Real.log (((2 * (m + 1) + 1 : ℕ) : ℝ) / 3) - Real.log (((2 * m + 1 : ℕ) : ℝ) / 3) ≤
          2 / ((2 * m + 1 : ℕ) : ℝ) := by
      have hdiv : (((2 * (m + 1) + 1 : ℕ) : ℝ) / 3) / (((2 * m + 1 : ℕ) : ℝ) / 3) =
          ((2 * (m + 1) + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by
        field_simp
      rw [← Real.log_div (by positivity) (by positivity), hdiv]
      have hle := Real.log_le_sub_one_of_pos (div_pos hpos3 hpos1)
      have hdiff : ((2 * (m + 1) + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) - 1 =
          2 / ((2 * m + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      linarith
    have hhalf : (1 / 2 : ℝ) * (2 / ((2 * m + 1 : ℕ) : ℝ)) = 1 / ((2 * m + 1 : ℕ) : ℝ) := by
      ring
    linarith

private lemma sum_odd_real (M : ℕ) :
    ∑ s ∈ range M, ((2 * s + 1 : ℕ) : ℝ) = (M : ℝ) ^ 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

end OMA.Proof_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1_H1

theorem SixCot.leading : OMA.R_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1.H1 := by
  intro M hM
  set N : ℝ := ((2 * M + 1 : ℕ) : ℝ)
  have hM_real : (50000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hN_eq : N = 2 * (M : ℝ) + 1 := by
    dsimp only [N]
    push_cast
    ring
  have hN_ge : (100001 : ℝ) ≤ N := by linarith
  have hN_pos : 0 < N := by linarith
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hθ0_pos : 0 < Real.pi / (2 * N) := by positivity
  have hθ0_lt : Real.pi / (2 * N) < Real.pi / 2 := by
    apply div_lt_div_of_pos_left hpi_pos (by positivity)
    linarith
  have hcot0 : 1 / (Real.pi / (2 * N)) - (Real.pi / (2 * N)) / 2 ≤ Real.cot (Real.pi / (2 * N)) :=
    OMA.Proof_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1_H1.cot_ge_inv_sub_half hθ0_pos hθ0_lt
  have hfac1 : (1.273 : ℝ) ≤ (2 / N) * Real.cot (Real.pi / (2 * N)) := by
    have hmul : (2 / N) * (1 / (Real.pi / (2 * N)) - (Real.pi / (2 * N)) / 2) ≤
        (2 / N) * Real.cot (Real.pi / (2 * N)) :=
      mul_le_mul_of_nonneg_left hcot0 (by positivity)
    have hsimp : (2 / N) * (1 / (Real.pi / (2 * N)) - (Real.pi / (2 * N)) / 2) =
        4 / Real.pi - Real.pi / (2 * N ^ 2) := by
      field_simp
      ring
    rw [hsimp] at hmul
    have h1 : (4 : ℝ) / 3.1416 ≤ 4 / Real.pi :=
      div_le_div_of_nonneg_left (by norm_num) hpi_pos hpi_lt.le
    have h2 : Real.pi / (2 * N ^ 2) ≤ 3.1416 / (2 * 100001 ^ 2) := by
      have hNsq : (100001 : ℝ) ^ 2 ≤ N ^ 2 := by nlinarith
      exact div_le_div₀ (by norm_num) hpi_lt.le (by positivity) (by linarith)
    linarith
  have hsum_ge :
      ∑ s ∈ Finset.range M,
          ((2 * N / Real.pi) * (1 / ((2 * s + 1 : ℕ) : ℝ)) -
            (Real.pi / (4 * N)) * ((2 * s + 1 : ℕ) : ℝ)) ≤
        ∑ s ∈ Finset.range M,
          Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * N)) := by
    apply Finset.sum_le_sum
    intro s hs
    have hsM : s < M := Finset.mem_range.mp hs
    have hodd_pos : (0 : ℝ) < ((2 * s + 1 : ℕ) : ℝ) := by positivity
    have hodd_lt : ((2 * s + 1 : ℕ) : ℝ) < N := by
      dsimp only [N]
      exact_mod_cast (show 2 * s + 1 < 2 * M + 1 by omega)
    have hθ_pos : 0 < Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * N) := by positivity
    have hθ_lt : Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * N) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hcot := OMA.Proof_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1_H1.cot_ge_inv_sub_half
      hθ_pos hθ_lt
    have heq : 1 / (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * N)) -
        (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * N)) / 2 =
        (2 * N / Real.pi) * (1 / ((2 * s + 1 : ℕ) : ℝ)) -
          (Real.pi / (4 * N)) * ((2 * s + 1 : ℕ) : ℝ) := by
      field_simp
      ring
    linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    OMA.Proof_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1_H1.sum_odd_real M] at hsum_ge
  have hharm := OMA.Proof_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1_H1.odd_harmonic_lower M
    (by omega)
  have hlog_ge : (15 : ℝ) * Real.log 2 ≤ Real.log (N / 3) := by
    have hpow : (2 : ℝ) ^ (15 : ℕ) ≤ N / 3 := by linarith
    have h1 := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h1
    simpa using h1
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hharm_num : (6.198 : ℝ) ≤ ∑ s ∈ Finset.range M, (1 : ℝ) / ((2 * s + 1 : ℕ) : ℝ) := by
    linarith
  have hmain_term : (2 * N / 3.1416) * 6.198 ≤
      (2 * N / Real.pi) * ∑ s ∈ Finset.range M, (1 : ℝ) / ((2 * s + 1 : ℕ) : ℝ) := by
    have h1 : 2 * N / 3.1416 ≤ 2 * N / Real.pi :=
      div_le_div_of_nonneg_left (by positivity) hpi_pos hpi_lt.le
    exact mul_le_mul h1 hharm_num (by positivity) (by positivity)
  have herr_term : (Real.pi / (4 * N)) * (M : ℝ) ^ 2 ≤ (3.1416 / 16) * N := by
    have hMsq : (M : ℝ) ^ 2 ≤ N ^ 2 / 4 := by nlinarith
    have h1 : (Real.pi / (4 * N)) * (M : ℝ) ^ 2 ≤ (Real.pi / (4 * N)) * (N ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left hMsq (by positivity)
    have h2 : (Real.pi / (4 * N)) * (N ^ 2 / 4) = (Real.pi / 16) * N := by
      field_simp
      ring
    nlinarith
  have hfac2 : (3.749 : ℝ) * N ≤
      ∑ s ∈ Finset.range M, Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * N)) := by
    have hcomb : (3.749 : ℝ) * N ≤ (2 * N / 3.1416) * 6.198 - (3.1416 / 16) * N := by
      have heq : (2 * N / 3.1416) * 6.198 - (3.1416 / 16) * N =
          (2 * 6.198 / 3.1416 - 3.1416 / 16) * N := by ring
      rw [heq]
      have hnum : (3.749 : ℝ) ≤ 2 * 6.198 / 3.1416 - 3.1416 / 16 := by norm_num
      exact mul_le_mul_of_nonneg_right hnum hN_pos.le
    linarith
  have hprod : (1.273 : ℝ) * ((3.749 : ℝ) * N) ≤
      (2 / N) * Real.cot (Real.pi / (2 * N)) *
        ∑ s ∈ Finset.range M, Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * N)) :=
    mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
  nlinarith

namespace SixCot

def gap (k r : ℕ) : ℕ := if 2*r < k then k-2*r else 2*r-k

theorem cot_bounds (x : ℝ) (hx : 0 < x) (hu : x < Real.pi / 2) :
    0 ≤ Real.cot x ∧ Real.cot x ≤ 1/x := by
  have h := Real.le_tan hx.le hu
  have he : Real.cot x = (Real.tan x)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, inv_div, Real.cot_eq_cos_div_sin]
  rw [he, ← one_div]
  exact ⟨div_nonneg zero_le_one (hx.le.trans h), one_div_le_one_div_of_le hx h⟩

theorem tan_bound (p k j : ℕ) (hk : 0 < k) (hodd : Odd k) :
    -(2*(k : ℝ)/Real.pi) * (1 / ((gap k (p*j%k) : ℕ) : ℝ)) ≤
      Real.tan (Real.pi*(p : ℝ)*j/k) := by
  let r := p*j%k
  have hr : r < k := Nat.mod_lt _ hk
  have hkR : (0 : ℝ) < k := by positivity
  have hpi := Real.pi_pos
  have hmod : (r : ℝ) + k * ((p*j/k : ℕ) : ℝ) = (p : ℝ)*j := by
    exact_mod_cast Nat.mod_add_div (p*j) k
  have angle : Real.pi*(p : ℝ)*j/k =
      Real.pi*(r : ℝ)/k + ((p*j/k : ℕ) : ℝ)*Real.pi := by
    rw [mul_assoc Real.pi (p : ℝ), ← hmod]
    field_simp
  rw [angle, Real.tan_add_nat_mul_pi]
  by_cases h : 2*r < k
  · have hhalf : Real.pi*(r : ℝ)/k ≤ Real.pi/2 := by
      apply (div_le_iff₀ hkR).mpr
      have h' : (2 : ℝ)*r < k := by exact_mod_cast h
      nlinarith
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (by positivity)) (Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity) hhalf)
  have hkr : k < 2*r := by obtain ⟨m, hm⟩ := hodd; omega
  have hgap : (gap k r : ℝ) = 2*(r : ℝ)-k := by
    rw [gap, if_neg h, Nat.cast_sub hkr.le]
    push_cast
    rfl
  let x := Real.pi*(gap k r : ℝ)/(2*k)
  have hg : (0 : ℝ) < gap k r := by
    rw [hgap, sub_pos]
    exact_mod_cast hkr
  have hx : 0 < x := by unfold x; positivity
  have hu : x < Real.pi/2 := by
    unfold x
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2*k)).mpr
    rw [hgap]
    have hr' : (r : ℝ) < k := by exact_mod_cast hr
    nlinarith
  have hangle : Real.pi*(r : ℝ)/k = Real.pi - (Real.pi/2 - x) := by
    unfold x
    rw [hgap]
    field_simp
    ring
  have ht : Real.tan (Real.pi*(r : ℝ)/k) = -Real.cot x := by
    rw [hangle, Real.tan_pi_sub, Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos,
      inv_div, Real.cot_eq_cos_div_sin]
  have hrec : -(2*(k : ℝ)/Real.pi) * (1/(gap k r : ℝ)) = -(1/x) := by
    unfold x
    field_simp
  rw [ht, hrec]
  exact neg_le_neg (cot_bounds x hx hu).2

end SixCot

namespace SixCot

def cost (K r : ℕ) : ℚ :=
  ∑ j ∈ Finset.range K, 1 / (gap (2*K+1) (r*(j+1)%(2*K+1)) : ℚ)

def harmonic (K : ℕ) : ℚ := ∑ j ∈ Finset.range K, 1 / (2*(j : ℚ)+1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- The six odd moduli only require checking their invertible residues. -/
theorem residue_cost :
    ∀ K ∈ Finset.Ico 1 7, ∀ r ∈ Finset.range (2*K+1),
      Nat.Coprime r (2*K+1) → cost K r = harmonic K := by
  decide +kernel

theorem cost_le (p K : ℕ) (hp : p.Prime) (hlarge : 13 < p)
    (hK : K ∈ Finset.Ico 1 7) : cost K p ≤ harmonic K := by
  have hbounds := Finset.mem_Ico.mp hK
  have hcop : Nat.Coprime p (2*K+1) :=
    Nat.coprime_of_lt_prime (by omega) (by omega) hp
  have hres : Nat.Coprime (p%(2*K+1)) (2*K+1) := by
    change Nat.gcd (p%(2*K+1)) (2*K+1) = 1
    rw [← Nat.gcd_rec]
    exact hcop.symm
  have he := residue_cost K hK _ (Finset.mem_range.mpr (Nat.mod_lt p (by omega))) hres
  simpa only [cost, Nat.mod_mul_mod] using he.le

theorem harmonic_sum :
    (∑ K ∈ Finset.Ico 1 7, harmonic K / (2*(K : ℚ)+1)) ≤ 4/3 := by
  decide +kernel

end SixCot

namespace SixCot
open Finset

def weight (K : ℕ) : ℚ := harmonic K / (2*(K : ℚ)+1)

theorem sum_tan (p K : ℕ) (hp : p.Prime) (hlarge : 13 < p) (hK : K ∈ Ico 1 7) :
    -(2*((2*K+1 : ℕ) : ℝ)/Real.pi) * (harmonic K : ℝ) ≤
      ∑ j ∈ range K, Real.tan (Real.pi*(p : ℝ)*((j+1 : ℕ) : ℝ)/((2*K+1 : ℕ) : ℝ)) := by
  have hc : (cost K p : ℝ) ≤ (harmonic K : ℝ) := by exact_mod_cast cost_le p K hp hlarge hK
  apply (mul_le_mul_of_nonpos_left hc (by exact neg_nonpos.mpr (by positivity))).trans
  have he : (cost K p : ℝ) = ∑ j ∈ range K,
      1 / (gap (2*K+1) (p*(j+1)%(2*K+1)) : ℝ) := by
    unfold cost
    push_cast
    rfl
  rw [he, mul_sum]
  exact sum_le_sum fun j _ => tan_bound p (2*K+1) (j+1) (by omega) ⟨K,rfl⟩

theorem one_term (p K : ℕ) (hp : p.Prime) (hlarge : 13 < p) (hK : K ∈ Ico 1 7) :
    -(4*(p : ℝ)/Real.pi^2)*(weight K : ℝ) ≤
    (Real.cot (Real.pi * ((2*K+1 : ℕ) : ℝ) / (2*(p : ℝ))) / ((2*K+1 : ℕ) : ℝ)) *
        ∑ j ∈ range K, Real.tan (Real.pi*(p : ℝ)*((j+1 : ℕ) : ℝ)/((2*K+1 : ℕ) : ℝ)) := by
  let k : ℝ := ((2*K+1 : ℕ) : ℝ)
  have hk : 0 < k := by dsimp [k]; positivity
  have hkp : k < p := by
    have := mem_Ico.mp hK
    dsimp only [k]
    exact_mod_cast (by omega : 2*K+1 < p)
  have hp0 : (0 : ℝ) < p := by positivity
  have hpi := Real.pi_pos
  have harg : Real.pi*k/(2*(p : ℝ)) < Real.pi/2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hcot := cot_bounds (Real.pi*k/(2*(p : ℝ))) (by positivity) harg
  have hcot' : Real.cot (Real.pi*k/(2*(p : ℝ))) / k ≤ (1/(Real.pi*k/(2*(p : ℝ))))/k :=
    div_le_div_of_nonneg_right hcot.2 hk.le
  have hh : (0 : ℝ) ≤ (harmonic K : ℝ) := by
    have : (0 : ℚ) ≤ harmonic K := by unfold harmonic; positivity
    exact_mod_cast this
  have hw : (weight K : ℝ) = (harmonic K : ℝ)/k := by
    unfold weight k
    push_cast
    rfl
  calc
    _ = (1/(Real.pi*k/(2*(p : ℝ))))/k * (-(2*k/Real.pi)*(harmonic K : ℝ)) := by
      rw [hw]
      field_simp
      ring
    _ ≤ (Real.cot (Real.pi*k/(2*(p : ℝ))) / k) * (-(2*k/Real.pi)*(harmonic K : ℝ)) :=
      mul_le_mul_of_nonpos_right hcot' (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) hh)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_tan p K hp hlarge hK) (div_nonneg hcot.1 hk.le)

theorem total (p : ℕ) (hp : p.Prime) (hlarge : 13 < p) :
    -(9/8 : ℝ)*(p : ℝ) ≤ 2 * ∑ K ∈ Ico 1 7,
      (Real.cot (Real.pi * ((2*K+1 : ℕ) : ℝ) / (2*(p : ℝ))) / ((2*K+1 : ℕ) : ℝ)) *
        ∑ j ∈ range K, Real.tan (Real.pi*(p : ℝ)*((j+1 : ℕ) : ℝ)/((2*K+1 : ℕ) : ℝ)) := by
  have hpi := Real.pi_pos
  have hw : (∑ K ∈ Ico 1 7, (weight K : ℝ)) ≤ 4/3 := by
    have h : ((∑ K ∈ Ico 1 7, weight K : ℚ) : ℝ) ≤ ((4/3 : ℚ) : ℝ) := by
      exact_mod_cast (show (∑ K ∈ Ico 1 7, weight K) ≤ 4/3 from harmonic_sum)
    push_cast at h
    exact h
  have hh := sum_le_sum (s := Ico 1 7) (fun K hK => one_term p K hp hlarge hK)
  rw [← mul_sum] at hh
  have he : (8 : ℝ)/Real.pi^2 * (4/3) ≤ 9/8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_d4]
  calc
    _ ≤ -(8/Real.pi^2*(4/3))*(p : ℝ) := mul_le_mul_of_nonneg_right (neg_le_neg he) (by positivity)
    _ = 2 * (-(4*(p : ℝ)/Real.pi^2)*(4/3)) := by ring
    _ ≤ 2 * (-(4*(p : ℝ)/Real.pi^2)* ∑ K ∈ Ico 1 7, (weight K : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_left hw (neg_nonpos.mpr (by positivity))) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)

end SixCot

theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1_H2_R1.H2 := by
  intro M hp hM
  have hlead := SixCot.leading M hM
  have hbound := SixCot.total (2*M+1) hp (by omega)
  exact le_trans (by linarith only [hlead]) hbound
