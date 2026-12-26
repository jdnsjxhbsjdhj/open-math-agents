import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1

open Finset

private theorem sum_shift_sq_le {N a : ℕ} {h : ℕ → ℝ} (hsupp : ∀ x ∉ Icc 1 N, h x = 0) :
    ∑ x ∈ Icc 1 N, (h (x + a)) ^ 2 ≤ ∑ y ∈ Icc 1 N, (h y) ^ 2 := by
  let S1 := (Icc 1 N).filter (fun x => x + a ≤ N)
  have h1 : ∑ x ∈ Icc 1 N, (h (x + a)) ^ 2 = ∑ x ∈ S1, (h (x + a)) ^ 2 := by
    symm
    apply Finset.sum_subset (filter_subset _ _)
    intro x hx hxnot
    have hgt : N < x + a := by
      by_contra hle
      exact hxnot (mem_filter.mpr ⟨hx, not_lt.mp hle⟩)
    have hnot : x + a ∉ Icc 1 N := by
      rw [mem_Icc]; omega
    rw [hsupp (x + a) hnot]
    norm_num
  rw [h1]
  have hinj : ∀ x ∈ S1, ∀ y ∈ S1, x + a = y + a → x = y := by
    intro x _ y _ hxy; omega
  have himg : S1.image (· + a) ⊆ Icc 1 N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hxIcc, hle⟩ := mem_filter.mp hx
    rw [mem_Icc] at hxIcc ⊢
    omega
  calc ∑ x ∈ S1, (h (x + a)) ^ 2
      = ∑ y ∈ S1.image (· + a), (h y) ^ 2 :=
          (Finset.sum_image (f := fun y => (h y) ^ 2) (fun x hx y hy hxy => hinj x hx y hy hxy)).symm
    _ ≤ ∑ y ∈ Icc 1 N, (h y) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => sq_nonneg _)

private theorem l2_ge_of_deriv_corr {N a : ℕ} {η : ℝ} {h φ : ℕ → ℝ}
    (hsupp : ∀ x ∉ Icc 1 N, h x = 0) (hφ : ∀ x, |φ x| ≤ 1)
    (hcorr : η * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * h (x + a) * φ x|) :
    η * (N : ℝ) ≤ ∑ x ∈ Icc 1 N, (h x) ^ 2 := by
  have hstep1 : |∑ x ∈ Icc 1 N, h x * h (x + a) * φ x| ≤
      ∑ x ∈ Icc 1 N, |h x| * |h (x + a)| := by
    calc |∑ x ∈ Icc 1 N, h x * h (x + a) * φ x|
        ≤ ∑ x ∈ Icc 1 N, |h x * h (x + a) * φ x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ Icc 1 N, |h x| * |h (x + a)| := by
          refine sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_mul]
          calc |h x| * |h (x + a)| * |φ x|
              ≤ |h x| * |h (x + a)| * 1 :=
                mul_le_mul_of_nonneg_left (hφ x) (by positivity)
            _ = |h x| * |h (x + a)| := mul_one _
  have hstep2 : ∑ x ∈ Icc 1 N, |h x| * |h (x + a)| ≤
      (1 / 2 : ℝ) * (∑ x ∈ Icc 1 N, (h x) ^ 2) + (1 / 2 : ℝ) * (∑ x ∈ Icc 1 N, (h (x + a)) ^ 2) := by
    rw [← mul_add, ← sum_add_distrib, Finset.mul_sum]
    refine sum_le_sum fun x _ => ?_
    have hsq : 0 ≤ (|h x| - |h (x + a)|) ^ 2 := sq_nonneg _
    have hx2 : |h x| ^ 2 = (h x) ^ 2 := sq_abs _
    have hxa2 : |h (x + a)| ^ 2 = (h (x + a)) ^ 2 := sq_abs _
    nlinarith
  have hstep3 : ∑ x ∈ Icc 1 N, (h (x + a)) ^ 2 ≤ ∑ x ∈ Icc 1 N, (h x) ^ 2 :=
    sum_shift_sq_le hsupp
  linarith

private theorem exp_ortho_sum {N : ℕ} (hN : 0 < N) {x y : ℕ}
    (hx : x ∈ Icc 1 N) (hy : y ∈ Icc 1 N) :
    ∑ k ∈ range N,
      Complex.exp (((2 * Real.pi * ((k : ℝ) * ((x : ℝ) - (y : ℝ)) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) =
      if x = y then (N : ℂ) else 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let ω : ℂ := Complex.exp (((2 * Real.pi * (((x : ℝ) - (y : ℝ)) / (N : ℝ)) : ℝ) : ℂ) * Complex.I)
  have hpow : ∀ k : ℕ,
      Complex.exp (((2 * Real.pi * ((k : ℝ) * ((x : ℝ) - (y : ℝ)) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) =
        ω ^ k := by
    intro k
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpow]
  by_cases hxy : x = y
  · subst hxy
    have hω1 : ω = 1 := by
      dsimp [ω]
      simp
    simp [hω1]
  · rw [if_neg hxy]
    have hωne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hre : 2 * Real.pi * (((x : ℝ) - (y : ℝ)) / (N : ℝ)) = (m : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hm
        simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.intCast_re, Complex.intCast_im] using him
      have hdiv : ((x : ℝ) - (y : ℝ)) / (N : ℝ) = (m : ℝ) := by
        have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
        nlinarith
      have hdiff : (x : ℝ) - (y : ℝ) = (m : ℝ) * (N : ℝ) := by
        field_simp [hNpos.ne'] at hdiv
        linarith
      have hdiff_int : (x : ℤ) - (y : ℤ) = m * (N : ℤ) := by exact_mod_cast hdiff
      rw [mem_Icc] at hx hy
      have hm0 : m = 0 := by nlinarith
      rw [hm0, zero_mul] at hdiff_int
      exact hxy (by omega)
    have hωN : ω ^ N = 1 := by
      dsimp [ω]
      rw [← Complex.exp_nat_mul]
      rw [Complex.exp_eq_one_iff]
      refine ⟨(x : ℤ) - (y : ℤ), ?_⟩
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      push_cast
      field_simp [hNne]
    rw [geom_sum_eq hωne, hωN, sub_self, zero_div]

private theorem parseval_sum {N : ℕ} (hN : 0 < N) (h : ℕ → ℝ) :
    ∑ k ∈ range N,
      ‖∑ x ∈ Icc 1 N, (h x : ℂ) *
        Complex.exp (((2 * Real.pi * ((k : ℝ) * (x : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      (N : ℝ) * ∑ x ∈ Icc 1 N, (h x) ^ 2 := by
  let S (k : ℕ) : ℂ := ∑ x ∈ Icc 1 N, (h x : ℂ) *
    Complex.exp (((2 * Real.pi * ((k : ℝ) * (x : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I)
  have hnorm_sq : ∀ k : ℕ, ‖S k‖ ^ 2 = (S k * starRingEnd ℂ (S k)).re := by
    intro k
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hsum_complex :
      ∑ k ∈ range N, S k * starRingEnd ℂ (S k) =
        ((N : ℝ) * ∑ x ∈ Icc 1 N, (h x) ^ 2 : ℝ) := by
    have hexp : ∀ k : ℕ, S k * starRingEnd ℂ (S k) =
        ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
          ((h x * h y : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ((k : ℝ) * ((x : ℝ) - (y : ℝ)) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      intro k
      dsimp [S]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      have hmul :
          ((h x : ℂ) * Complex.exp (((2 * Real.pi * ((k : ℝ) * (x : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I)) *
          ((h y : ℂ) * Complex.exp (((2 * Real.pi * ((k : ℝ) * (y : ℝ) / (N : ℝ)) : ℝ) : ℂ) * -Complex.I)) =
          ((h x * h y : ℝ) : ℂ) *
            (Complex.exp (((2 * Real.pi * ((k : ℝ) * (x : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) *
             Complex.exp (((2 * Real.pi * ((k : ℝ) * (y : ℝ) / (N : ℝ)) : ℝ) : ℂ) * -Complex.I)) := by
        push_cast; ring
      rw [hmul, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    calc ∑ x ∈ Icc 1 N, ∑ k ∈ range N, ∑ y ∈ Icc 1 N,
            ((h x * h y : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * ((k : ℝ) * ((x : ℝ) - (y : ℝ)) / (N : ℝ)) : ℝ) : ℂ) * Complex.I)
        = ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ k ∈ range N,
            ((h x * h y : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * ((k : ℝ) * ((x : ℝ) - (y : ℝ)) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
            ((h x * h y : ℝ) : ℂ) * (if x = y then (N : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
          rw [← Finset.mul_sum, exp_ortho_sum hN hx hy]
      _ = ∑ x ∈ Icc 1 N, ((h x * h x : ℝ) : ℂ) * (N : ℂ) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [hx]
      _ = ((N : ℝ) * ∑ x ∈ Icc 1 N, (h x) ^ 2 : ℝ) := by
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
  calc ∑ k ∈ range N, ‖S k‖ ^ 2
      = ∑ k ∈ range N, (S k * starRingEnd ℂ (S k)).re := by simp_rw [hnorm_sq]
    _ = (∑ k ∈ range N, S k * starRingEnd ℂ (S k)).re := by rw [← Complex.re_sum]
    _ = (N : ℝ) * ∑ x ∈ Icc 1 N, (h x) ^ 2 := by rw [hsum_complex, Complex.ofReal_re]

end OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1

theorem OMA.solution :
    OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  open Finset OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1 in
  intro N η h φ a hN hηpos _ _ hsupp hφ _ hcorr
  have hNpos_nat : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos_nat
  have hl2 : η * (N : ℝ) ≤ ∑ x ∈ Icc 1 N, (h x) ^ 2 := l2_ge_of_deriv_corr hsupp hφ hcorr
  let S (k : ℕ) : ℂ := ∑ x ∈ Icc 1 N, (h x : ℂ) *
    Complex.exp (((2 * Real.pi * ((k : ℝ) * (x : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I)
  have hpars : ∑ k ∈ range N, ‖S k‖ ^ 2 = (N : ℝ) * ∑ x ∈ Icc 1 N, (h x) ^ 2 :=
    parseval_sum hNpos_nat h
  have hsum_ge : (N : ℝ) * (η * (N : ℝ)) ≤ ∑ k ∈ range N, ‖S k‖ ^ 2 := by
    rw [hpars]
    exact mul_le_mul_of_nonneg_left hl2 hNpos.le
  have hex : ∃ k ∈ range N, η * (N : ℝ) ≤ ‖S k‖ ^ 2 := by
    by_contra hall
    push Not at hall
    have hlt : ∑ k ∈ range N, ‖S k‖ ^ 2 < ∑ _k ∈ range N, (η * (N : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    linarith
  obtain ⟨k, _, hk⟩ := hex
  have hnorm_ge : Real.sqrt (η * (N : ℝ)) ≤ ‖S k‖ := by
    have h1 : Real.sqrt (η * (N : ℝ)) ≤ Real.sqrt (‖S k‖ ^ 2) := Real.sqrt_le_sqrt hk
    rwa [Real.sqrt_sq (norm_nonneg _)] at h1
  have hre_im : ‖S k‖ ≤ |(S k).re| + |(S k).im| := by
    have hsq : ‖S k‖ ^ 2 ≤ (|(S k).re| + |(S k).im|) ^ 2 := by
      have h1 : ‖S k‖ ^ 2 = (S k).re ^ 2 + (S k).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      have h2 : |(S k).re| ^ 2 = (S k).re ^ 2 := sq_abs _
      have h3 : |(S k).im| ^ 2 = (S k).im ^ 2 := sq_abs _
      have h4 : 0 ≤ |(S k).re| * |(S k).im| := by positivity
      nlinarith
    have hnonneg : 0 ≤ |(S k).re| + |(S k).im| := by positivity
    nlinarith [norm_nonneg (S k)]
  have hre_eq : (S k).re =
      ∑ x ∈ Icc 1 N, h x * Real.cos (2 * Real.pi * (((k : ℝ) / (N : ℝ)) * (x : ℝ) + 0)) := by
    dsimp [S]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
    ring_nf
  have him_eq : (S k).im =
      ∑ x ∈ Icc 1 N, h x * Real.cos (2 * Real.pi * (((k : ℝ) / (N : ℝ)) * (x : ℝ) + (-1 / 4))) := by
    dsimp [S]
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos (2 * Real.pi * (((k : ℝ) / (N : ℝ)) * (x : ℝ) + (-1 / 4))) =
        Real.sin (2 * Real.pi * ((k : ℝ) * (x : ℝ) / (N : ℝ))) := by
      have harg : 2 * Real.pi * (((k : ℝ) / (N : ℝ)) * (x : ℝ) + (-1 / 4)) =
          2 * Real.pi * ((k : ℝ) * (x : ℝ) / (N : ℝ)) - Real.pi / 2 := by ring
      rw [harg, Real.cos_sub_pi_div_two]
    rw [hcos]
    ring
  by_cases hcase : Real.sqrt (η * (N : ℝ)) / 2 ≤ |(S k).re|
  · exact ⟨(k : ℝ) / (N : ℝ), 0, by rwa [← hre_eq]⟩
  · refine ⟨(k : ℝ) / (N : ℝ), -1 / 4, ?_⟩
    rw [← him_eq]
    linarith
