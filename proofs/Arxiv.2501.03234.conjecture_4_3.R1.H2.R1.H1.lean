import OMAReductions.R_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1

/-!
Proof of `OMA.R_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1.H1`: for all `M ≥ 50000`,
`(9 / 2) * (2 * M + 1) < (2 / (2 * M + 1)) * cot (π / (2 * (2 * M + 1))) * ∑_{s < M} cot (π * (2 * s + 1) / (2 * (2 * M + 1)))`.

We combine three elementary estimates:
1. `cot x ≥ 1 / x - x / 2` for `0 < x < π / 2` (from `sin x < x` and `1 - x ^ 2 / 2 ≤ cos x`).
2. `∑_{s < M} 1 / (2 * s + 1) ≥ 1 + (1 / 2) * log ((2 * M + 1) / 3)` for `M ≥ 1`
   (by induction using `log (1 + t) ≤ t`).
3. `∑_{s < M} (2 * s + 1) = M ^ 2 < (2 * M + 1) ^ 2 / 4`.

For `M ≥ 50000`, `2 * M + 1 ≥ 100001 > 3 * 2 ^ 15`, so `Real.log_two_gt_d9`, `Real.pi_gt_d4`,
and `Real.pi_lt_d4` give `(2 / N) * cot (π / (2 * N)) > 1.273` and the sum is `> 3.749 * N`,
whose product exceeds `4.77 * N > (9 / 2) * N`.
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

theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1.H1 := by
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
