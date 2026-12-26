import OMAReductions.R_Erdos357_erdos_357_variants_infinite_set_density_R3
import Mathlib

-- Step Erdos357.erdos_357.variants.infinite_set_density.R3.H1
-- Credit: @longvvy

/-!
Bounded-step finite Furstenberg–Sárközy theorem via a self-contained finite Fourier
density-increment argument on `Finset.range P` (`P = 2 * N + 1`) and an elementary
two-phase Weyl inequality for quadratic exponential sums.
-/

namespace SarkozyProof

open Finset

/- Section 1: Additive character `e`, distance to integers `distZ`, geometric sums -/

noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

lemma e_zero : e 0 = 1 := by
  simp [e]

lemma e_add (t s : ℝ) : e (t + s) = e t * e s := by
  simp only [e, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_neg (t : ℝ) : e (-t) = starRingEnd ℂ (e t) := by
  simp only [e, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  simpa [e] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

lemma e_add_int (t : ℝ) (k : ℤ) : e (t + (k : ℝ)) = e t := by
  rw [e_add, e_int, mul_one]

lemma e_mul_nat (t : ℝ) (n : ℕ) : e (t * (n : ℝ)) = (e t) ^ n := by
  induction n with
  | zero => simp [e_zero]
  | succ n ih =>
    push_cast
    rw [mul_add, mul_one, e_add, ih, pow_succ]

lemma norm_e_sub_one_eq (t : ℝ) : ‖e t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have hsq : ‖e t - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * t)|) ^ 2 := by
    set x : ℝ := 2 * Real.pi * t
    have hexp : e t = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
      unfold e
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hexp]
    have hre : ((Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I - 1).re = Real.cos x - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : ((Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I - 1).im = Real.sin x := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcos : Real.cos x = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
      have h1 := Real.cos_two_mul' (Real.pi * t)
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * t)
      have h2 : 2 * (Real.pi * t) = x := by simp [x]; ring
      rw [h2] at h1
      linarith
    have hsin : Real.sin x = 2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) := by
      have h1 := Real.sin_two_mul (Real.pi * t)
      have h2 : 2 * (Real.pi * t) = x := by simp [x]; ring
      rwa [h2] at h1
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * t)
    rw [hcos, hsin, mul_pow, sq_abs]
    nlinarith
  have h1 : 0 ≤ ‖e t - 1‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (Real.pi * t)| := by positivity
  nlinarith

lemma norm_e_sub_one_le (t : ℝ) : ‖e t - 1‖ ≤ 2 * Real.pi * |t| := by
  rw [norm_e_sub_one_eq]
  have h : |Real.sin (Real.pi * t)| ≤ |Real.pi * t| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at h
  linarith

noncomputable def distZ (t : ℝ) : ℝ := |t - (round t : ℝ)|

lemma distZ_nonneg (t : ℝ) : 0 ≤ distZ t := abs_nonneg _

lemma distZ_le_half (t : ℝ) : distZ t ≤ 1 / 2 := abs_sub_round t

lemma distZ_le_abs_sub_int (t : ℝ) (k : ℤ) : distZ t ≤ |t - (k : ℝ)| := by
  unfold distZ
  by_cases hk : k = round t
  · subst hk; exact le_rfl
  · have hdiff_ne : round t - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
    have h1 : (1 : ℝ) ≤ |(round t : ℝ) - (k : ℝ)| := by
      have hz : (1 : ℤ) ≤ |round t - k| := Int.one_le_abs hdiff_ne
      exact_mod_cast hz
    have hhalf : |t - (round t : ℝ)| ≤ 1 / 2 := abs_sub_round t
    have htri : |(round t : ℝ) - (k : ℝ)| ≤ |t - (k : ℝ)| + |t - (round t : ℝ)| := by
      have heq : (round t : ℝ) - (k : ℝ) = (t - (k : ℝ)) - (t - (round t : ℝ)) := by ring
      rw [heq]
      exact abs_sub _ _
    linarith

lemma distZ_add_int (t : ℝ) (k : ℤ) : distZ (t + (k : ℝ)) = distZ t := by
  apply le_antisymm
  · have h := distZ_le_abs_sub_int (t + (k : ℝ)) (round t + k)
    push_cast at h
    simp only [distZ, add_sub_add_right_eq_sub] at h ⊢
    exact h
  · have h := distZ_le_abs_sub_int t (round (t + (k : ℝ)) - k)
    push_cast at h
    have heq : t - ((round (t + (k : ℝ)) : ℝ) - (k : ℝ)) = (t + (k : ℝ)) - (round (t + (k : ℝ)) : ℝ) := by ring
    rw [heq] at h
    exact h

lemma distZ_add_ge_sub (x y : ℝ) : distZ x - |y| ≤ distZ (x + y) := by
  have h := distZ_le_abs_sub_int x (round (x + y))
  have htri : |x - (round (x + y) : ℝ)| ≤ |(x + y) - (round (x + y) : ℝ)| + |y| := by
    have : x - (round (x + y) : ℝ) = ((x + y) - (round (x + y) : ℝ)) - y := by ring
    rw [this]
    exact abs_sub _ _
  unfold distZ at *
  linarith

lemma distZ_eq_abs_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) : distZ t = |t| := by
  apply le_antisymm
  · simpa using distZ_le_abs_sub_int t 0
  · by_cases h0 : round t = 0
    · simp [distZ, h0]
    · have hk : (1 : ℝ) ≤ |(round t : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |round t| := Int.one_le_abs h0
        exact_mod_cast h1
      have htri : |(round t : ℝ)| - |t| ≤ |t - (round t : ℝ)| := by
        have := abs_sub_abs_le_abs_sub (round t : ℝ) t
        rw [abs_sub_comm] at this
        linarith
      unfold distZ
      linarith

lemma distZ_eq_min_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    distZ t = min t (1 - t) := by
  by_cases h : t ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    rw [distZ_eq_abs_of_abs_le_half (by rw [abs_of_nonneg ht0]; linarith), abs_of_nonneg ht0]
  · push Not at h
    rw [min_eq_right (by linarith)]
    have hshift : distZ t = distZ (t - 1) := by
      have h1 := distZ_add_int (t - 1) 1
      have h2 : t - 1 + ((1 : ℤ) : ℝ) = t := by norm_num
      rwa [h2] at h1
    rw [hshift, distZ_eq_abs_of_abs_le_half]
    · rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith)]; linarith

lemma norm_e_sub_one_ge (t : ℝ) : 4 * distZ t ≤ ‖e t - 1‖ := by
  set u := t - (round t : ℝ)
  have heq : e t = e u := by
    have : t = u + ((round t : ℤ) : ℝ) := by simp [u]
    rw [this, e_add_int]
  rw [heq, norm_e_sub_one_eq]
  have hu : |u| ≤ 1 / 2 := abs_sub_round t
  have hsin_eq : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    rcases le_or_gt 0 u with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · nlinarith [Real.pi_pos, abs_of_nonneg h0 ▸ hu]
    · rw [abs_of_neg h0]
      have hmul : Real.pi * (-u) = -(Real.pi * u) := by ring
      rw [hmul, Real.sin_neg]
      have hneg_sin : Real.sin (Real.pi * u) ≤ 0 := by
        have hpos_sin : 0 ≤ Real.sin (-(Real.pi * u)) := by
          apply Real.sin_nonneg_of_nonneg_of_le_pi
          · have : 0 < -u := by linarith
            nlinarith [Real.pi_pos]
          · nlinarith [Real.pi_pos, abs_of_neg h0 ▸ hu]
        rw [Real.sin_neg] at hpos_sin
        linarith
      exact abs_of_nonpos hneg_sin
  rw [hsin_eq]
  have hj := Real.mul_le_sin (show 0 ≤ Real.pi * |u| by positivity)
    (show Real.pi * |u| ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hj2 : 2 * |u| ≤ Real.sin (Real.pi * |u|) := by
    calc 2 * |u| = 2 / Real.pi * (Real.pi * |u|) := by field_simp
      _ ≤ Real.sin (Real.pi * |u|) := hj
  change 4 * |u| ≤ 2 * Real.sin (Real.pi * |u|)
  linarith

lemma geom_sum_e_le_card (L : ℕ) (t : ℝ) :
    ‖∑ m ∈ Finset.range L, e (t * (m : ℝ))‖ ≤ (L : ℝ) := by
  calc ‖∑ m ∈ Finset.range L, e (t * (m : ℝ))‖
      ≤ ∑ m ∈ Finset.range L, ‖e (t * (m : ℝ))‖ := norm_sum_le _ _
    _ = ∑ _m ∈ Finset.range L, (1 : ℝ) := by simp [norm_e]
    _ = (L : ℝ) := by simp

lemma geom_sum_e_le_inv (L : ℕ) {t : ℝ} (ht : 0 < distZ t) :
    ‖∑ m ∈ Finset.range L, e (t * (m : ℝ))‖ ≤ 1 / (2 * distZ t) := by
  have hlow : 4 * distZ t ≤ ‖e t - 1‖ := norm_e_sub_one_ge t
  have hmul : (∑ m ∈ Finset.range L, e (t * (m : ℝ))) * (e t - 1) = (e t) ^ L - 1 := by
    have hrew : (∑ m ∈ Finset.range L, e (t * (m : ℝ))) = ∑ m ∈ Finset.range L, (e t) ^ m :=
      Finset.sum_congr rfl fun m _ => e_mul_nat t m
    rw [hrew, geom_sum_mul]
  have hnorm : ‖∑ m ∈ Finset.range L, e (t * (m : ℝ))‖ * ‖e t - 1‖ ≤ 2 := by
    rw [← norm_mul, hmul]
    calc ‖(e t) ^ L - 1‖ ≤ ‖(e t) ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow, norm_e]; norm_num
  rw [le_div_iff₀ (by positivity)]
  calc ‖∑ m ∈ Finset.range L, e (t * (m : ℝ))‖ * (2 * distZ t)
      = (1 / 2) * (‖∑ m ∈ Finset.range L, e (t * (m : ℝ))‖ * (4 * distZ t)) := by ring
    _ ≤ (1 / 2) * (‖∑ m ∈ Finset.range L, e (t * (m : ℝ))‖ * ‖e t - 1‖) := by gcongr
    _ ≤ (1 / 2) * 2 := by gcongr
    _ = 1 := by norm_num

/- Section 2: Discrete Fourier Transform on `Finset.range P` -/

noncomputable def dft (P : ℕ) (g : ℕ → ℂ) (r : ℕ) : ℂ :=
  ∑ x ∈ Finset.range P, g x * e ((r : ℝ) * (x : ℝ) / (P : ℝ))

lemma sum_e_div_eq {P : ℕ} (hP : 0 < P) {k : ℤ} (hk : |k| < (P : ℤ)) :
    ∑ r ∈ Finset.range P, e ((r : ℝ) * (k : ℝ) / (P : ℝ)) = if k = 0 then (P : ℂ) else 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [e_zero]
  · rw [if_neg hk0]
    set t : ℝ := (k : ℝ) / (P : ℝ)
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
    have hrew : ∀ r : ℕ, e ((r : ℝ) * (k : ℝ) / (P : ℝ)) = (e t) ^ r := fun r => by
      rw [← e_mul_nat]
      congr 1
      simp only [t]
      ring
    simp_rw [hrew]
    have hne : e t - 1 ≠ 0 := by
      intro hzero
      have hn : ‖e t - 1‖ = 0 := by simp [hzero]
      have hd0 : distZ t = 0 := by
        have h1 := norm_e_sub_one_ge t
        have h2 := distZ_nonneg t
        linarith
      unfold distZ at hd0
      have htint : t = (round t : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp hd0)
      have hmulP : (k : ℝ) = (round t : ℝ) * (P : ℝ) := by
        have := congrArg (· * (P : ℝ)) htint
        simp only [t] at this
        rwa [div_mul_cancel₀ _ hP0.ne'] at this
      have hmulZ : k = round t * (P : ℤ) := by exact_mod_cast hmulP
      have hround_ne : round t ≠ 0 := by
        intro hr0
        rw [hr0, zero_mul] at hmulZ
        exact hk0 hmulZ
      have h1 : (1 : ℤ) ≤ |round t| := Int.one_le_abs hround_ne
      have h2 : (P : ℤ) ≤ |k| := by
        rw [hmulZ, abs_mul, abs_of_pos (show (0 : ℤ) < (P : ℤ) by exact_mod_cast hP)]
        nlinarith
      omega
    have hprod : (∑ r ∈ Finset.range P, (e t) ^ r) * (e t - 1) = 0 := by
      rw [geom_sum_mul, ← e_mul_nat]
      have htP : t * (P : ℝ) = (k : ℝ) := by
        simp only [t]
        exact div_mul_cancel₀ _ hP0.ne'
      rw [htP, e_int, sub_self]
    exact (mul_eq_zero.mp hprod).resolve_right hne

lemma dft_parseval {P : ℕ} (hP : 0 < P) (g : ℕ → ℂ) :
    ∑ r ∈ Finset.range P, ‖dft P g r‖ ^ 2 = (P : ℝ) * ∑ x ∈ Finset.range P, ‖g x‖ ^ 2 := by
  have hC : (∑ r ∈ Finset.range P, dft P g r * starRingEnd ℂ (dft P g r)) =
      (P : ℂ) * ∑ x ∈ Finset.range P, g x * starRingEnd ℂ (g x) := by
    simp only [dft, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext y
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ Finset.range P,
        ∑ y ∈ Finset.range P, ∑ r ∈ Finset.range P,
          g x * e ((r : ℝ) * (x : ℝ) / (P : ℝ)) *
            (starRingEnd ℂ (g y) * starRingEnd ℂ (e ((r : ℝ) * (y : ℝ) / (P : ℝ)))) =
        (P : ℂ) * (g x * starRingEnd ℂ (g x)) := by
      intro x hx
      have hstep : ∀ y ∈ Finset.range P,
          ∑ r ∈ Finset.range P,
            g x * e ((r : ℝ) * (x : ℝ) / (P : ℝ)) *
              (starRingEnd ℂ (g y) * starRingEnd ℂ (e ((r : ℝ) * (y : ℝ) / (P : ℝ)))) =
          if y = x then (P : ℂ) * (g x * starRingEnd ℂ (g x)) else 0 := by
        intro y hy
        have hfact : ∀ r : ℕ,
            g x * e ((r : ℝ) * (x : ℝ) / (P : ℝ)) *
              (starRingEnd ℂ (g y) * starRingEnd ℂ (e ((r : ℝ) * (y : ℝ) / (P : ℝ)))) =
            (g x * starRingEnd ℂ (g y)) * e ((r : ℝ) * (((x : ℤ) - (y : ℤ) : ℤ) : ℝ) / (P : ℝ)) := by
          intro r
          have hmul : g x * e ((r : ℝ) * (x : ℝ) / (P : ℝ)) *
              (starRingEnd ℂ (g y) * starRingEnd ℂ (e ((r : ℝ) * (y : ℝ) / (P : ℝ)))) =
            (g x * starRingEnd ℂ (g y)) *
              (e ((r : ℝ) * (x : ℝ) / (P : ℝ)) * starRingEnd ℂ (e ((r : ℝ) * (y : ℝ) / (P : ℝ)))) := by
            ring
          rw [hmul, ← e_neg, ← e_add]
          congr 2
          push_cast
          ring
        simp_rw [hfact, ← Finset.mul_sum]
        have hxP : x < P := Finset.mem_range.mp hx
        have hyP : y < P := Finset.mem_range.mp hy
        have hk : |(x : ℤ) - (y : ℤ)| < (P : ℤ) := by
          rw [abs_lt]; omega
        rw [sum_e_div_eq hP hk]
        by_cases hyx : y = x
        · subst hyx
          simp [mul_comm]
        · have hne : (x : ℤ) - (y : ℤ) ≠ 0 := by omega
          simp [hyx, hne]
      rw [Finset.sum_congr rfl hstep]
      simp [hx]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hre := congrArg Complex.re hC
  simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at hre
  have hnorm_eq : ∀ z : ℂ, (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have h1 : ∀ r : ℕ, (dft P g r).re * (starRingEnd ℂ (dft P g r)).re -
      (dft P g r).im * (starRingEnd ℂ (dft P g r)).im = ‖dft P g r‖ ^ 2 := fun r => by
    simpa [Complex.mul_re] using hnorm_eq (dft P g r)
  have h2 : ∀ x : ℕ, (g x).re * (starRingEnd ℂ (g x)).re -
      (g x).im * (starRingEnd ℂ (g x)).im = ‖g x‖ ^ 2 := fun x => by
    simpa [Complex.mul_re] using hnorm_eq (g x)
  simp_rw [h1, h2] at hre
  exact hre

lemma dft_triple_corr {N P : ℕ} (hP : 0 < P) (hNP : 2 * N ≤ P)
    (f g h : ℕ → ℂ)
    (hg : ∀ x, N ≤ x → g x = 0)
    (hh : ∀ s, N ≤ s → h s = 0) :
    ∑ r ∈ Finset.range P,
        dft P f r * starRingEnd ℂ (dft P g r) * starRingEnd ℂ (dft P h r) =
      (P : ℂ) * ∑ x ∈ Finset.range N, ∑ s ∈ Finset.range N,
        f (x + s) * starRingEnd ℂ (g x) * starRingEnd ℂ (h s) := by
  have hNg : ∀ r, dft P g r = ∑ x ∈ Finset.range N, g x * e ((r : ℝ) * (x : ℝ) / (P : ℝ)) := by
    intro r
    unfold dft
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro x _ hxN
    rw [hg x (by simpa [Finset.mem_range] using hxN), zero_mul]
  have hNh : ∀ r, dft P h r = ∑ s ∈ Finset.range N, h s * e ((r : ℝ) * (s : ℝ) / (P : ℝ)) := by
    intro r
    unfold dft
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro s _ hsN
    rw [hh s (by simpa [Finset.mem_range] using hsN), zero_mul]
  simp_rw [hNg, hNh]
  simp only [dft, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  -- Move r inside y, x, s: currently ∑ r, ∑ s, ∑ x, ∑ y
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext s
    rw [Finset.sum_comm]
    arg 2; ext x
    rw [Finset.sum_comm]
  -- Now ∑ s, ∑ x, ∑ y, ∑ r; swap s and x to get ∑ x, ∑ s, ∑ y, ∑ r
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  refine Finset.sum_congr rfl fun s hs => ?_
  have hxN : x < N := Finset.mem_range.mp hx
  have hsN : s < N := Finset.mem_range.mp hs
  have hxsP : x + s ∈ Finset.range P := Finset.mem_range.mpr (by omega)
  have hinner : ∀ y ∈ Finset.range P,
      ∑ r ∈ Finset.range P,
        f y * e ((r : ℝ) * (y : ℝ) / (P : ℝ)) *
          (starRingEnd ℂ (g x) * starRingEnd ℂ (e ((r : ℝ) * (x : ℝ) / (P : ℝ)))) *
          (starRingEnd ℂ (h s) * starRingEnd ℂ (e ((r : ℝ) * (s : ℝ) / (P : ℝ)))) =
      if y = x + s then (P : ℂ) * (f (x + s) * starRingEnd ℂ (g x) * starRingEnd ℂ (h s)) else 0 := by
    intro y hy
    have hfact : ∀ r : ℕ,
        f y * e ((r : ℝ) * (y : ℝ) / (P : ℝ)) *
          (starRingEnd ℂ (g x) * starRingEnd ℂ (e ((r : ℝ) * (x : ℝ) / (P : ℝ)))) *
          (starRingEnd ℂ (h s) * starRingEnd ℂ (e ((r : ℝ) * (s : ℝ) / (P : ℝ)))) =
        (f y * starRingEnd ℂ (g x) * starRingEnd ℂ (h s)) *
          e ((r : ℝ) * (((y : ℤ) - ((x + s : ℕ) : ℤ) : ℤ) : ℝ) / (P : ℝ)) := by
      intro r
      have hmul : f y * e ((r : ℝ) * (y : ℝ) / (P : ℝ)) *
          (starRingEnd ℂ (g x) * starRingEnd ℂ (e ((r : ℝ) * (x : ℝ) / (P : ℝ)))) *
          (starRingEnd ℂ (h s) * starRingEnd ℂ (e ((r : ℝ) * (s : ℝ) / (P : ℝ)))) =
        (f y * starRingEnd ℂ (g x) * starRingEnd ℂ (h s)) *
          (e ((r : ℝ) * (y : ℝ) / (P : ℝ)) * starRingEnd ℂ (e ((r : ℝ) * (x : ℝ) / (P : ℝ))) *
            starRingEnd ℂ (e ((r : ℝ) * (s : ℝ) / (P : ℝ)))) := by ring
      rw [hmul, ← e_neg, ← e_neg, ← e_add, ← e_add]
      congr 2
      push_cast
      ring
    simp_rw [hfact, ← Finset.mul_sum]
    have hyP : y < P := Finset.mem_range.mp hy
    have hk : |(y : ℤ) - ((x + s : ℕ) : ℤ)| < (P : ℤ) := by
      rw [abs_lt]; omega
    rw [sum_e_div_eq hP hk]
    by_cases hyxs : y = x + s
    · subst hyxs
      simp [mul_comm]
    · have hne : (y : ℤ) - ((x + s : ℕ) : ℤ) ≠ 0 := by omega
      rw [if_neg hyxs, if_neg hne, mul_zero]
  rw [Finset.sum_congr rfl hinner]
  simp [hxsP]

/- Section 3: Dirichlet's approximation theorem & harmonic sum bounds -/

lemma dirichlet_approx (β : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ q : ℕ, ∃ a : ℤ, 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime a.natAbs q ∧
      |β - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  let bucket : Fin (Q + 1) → Fin Q := fun k =>
    ⟨Nat.floor ((Q : ℝ) * Int.fract ((k : ℕ) * β)), by
      have hf0 : 0 ≤ Int.fract ((k : ℕ) * β) := Int.fract_nonneg _
      have hf1 : Int.fract ((k : ℕ) * β) < 1 := Int.fract_lt_one _
      have hlt : (Q : ℝ) * Int.fract ((k : ℕ) * β) < (Q : ℝ) := by nlinarith
      exact (Nat.floor_lt (by positivity)).mpr hlt⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this j i hij.symm heq.symm (by omega)
  let q₀ : ℕ := (j : ℕ) - (i : ℕ)
  have hq₀_pos : 1 ≤ q₀ := by omega
  have hq₀_le : q₀ ≤ Q := by omega
  let a₀ : ℤ := ⌊((j : ℕ) : ℝ) * β⌋ - ⌊((i : ℕ) : ℝ) * β⌋
  have hdiff : (q₀ : ℝ) * β - (a₀ : ℝ) = Int.fract ((j : ℕ) * β) - Int.fract ((i : ℕ) * β) := by
    have hqcast : (q₀ : ℝ) = ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) := by
      simp [q₀, Nat.cast_sub hlt.le]
    simp only [a₀, hqcast, Int.fract]
    push_cast
    ring
  have hfloor_eq : Nat.floor ((Q : ℝ) * Int.fract ((i : ℕ) * β)) =
      Nat.floor ((Q : ℝ) * Int.fract ((j : ℕ) * β)) := congrArg Fin.val heq
  set b : ℕ := Nat.floor ((Q : ℝ) * Int.fract ((i : ℕ) * β))
  have hi_lo : (b : ℝ) ≤ (Q : ℝ) * Int.fract ((i : ℕ) * β) :=
    Nat.floor_le (by have := Int.fract_nonneg ((i : ℕ) * β); positivity)
  have hi_hi : (Q : ℝ) * Int.fract ((i : ℕ) * β) < (b : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hj_lo : (b : ℝ) ≤ (Q : ℝ) * Int.fract ((j : ℕ) * β) := by
    rw [hfloor_eq]
    exact Nat.floor_le (by have := Int.fract_nonneg ((j : ℕ) * β); positivity)
  have hj_hi : (Q : ℝ) * Int.fract ((j : ℕ) * β) < (b : ℝ) + 1 := by
    rw [hfloor_eq]
    exact Nat.lt_floor_add_one _
  have hQdiff : |(Q : ℝ) * (Int.fract ((j : ℕ) * β) - Int.fract ((i : ℕ) * β))| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hbound₀ : |(q₀ : ℝ) * β - (a₀ : ℝ)| ≤ 1 / (Q : ℝ) := by
    rw [hdiff, le_div_iff₀ hQpos, mul_comm]
    rwa [abs_mul, abs_of_pos hQpos] at hQdiff
  let g : ℕ := Nat.gcd a₀.natAbs q₀
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (by
    intro h0
    have := (Nat.gcd_eq_zero_iff.mp h0).2
    omega)
  have hg_dvd_q : g ∣ q₀ := Nat.gcd_dvd_right _ _
  have hg_dvd_a : (g : ℤ) ∣ a₀ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  let q : ℕ := q₀ / g
  let a : ℤ := a₀ / (g : ℤ)
  have hqg : q * g = q₀ := Nat.div_mul_cancel hg_dvd_q
  have hag : a * (g : ℤ) = a₀ := Int.ediv_mul_cancel hg_dvd_a
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0, zero_mul] at hqg
    omega)
  have hq_le : q ≤ Q := le_trans (Nat.div_le_self q₀ g) hq₀_le
  have hcop : Nat.Coprime a.natAbs q := by
    have ha_abs : a.natAbs = a₀.natAbs / g := by
      have h1 : a.natAbs * g = a₀.natAbs := by
        have := congrArg Int.natAbs hag
        simpa [Int.natAbs_mul] using this
      exact Nat.eq_div_of_mul_eq_left (by omega) h1
    rw [ha_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hfrac : (a : ℝ) / (q : ℝ) = (a₀ : ℝ) / (q₀ : ℝ) := by
    have hgR : (g : ℝ) ≠ 0 := by positivity
    have hqR : (q : ℝ) ≠ 0 := by positivity
    have hq₀R : (q₀ : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast hqg.symm
    have ha₀R : (a₀ : ℝ) = (a : ℝ) * (g : ℝ) := by exact_mod_cast hag.symm
    rw [hq₀R, ha₀R]
    field_simp
  refine ⟨q, a, hq_pos, hq_le, hcop, ?_⟩
  rw [hfrac]
  have hq₀_posR : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pos
  have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hq_le_q₀R : (q : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast Nat.div_le_self q₀ g
  have h1 : β - (a₀ : ℝ) / (q₀ : ℝ) = ((q₀ : ℝ) * β - (a₀ : ℝ)) / (q₀ : ℝ) := by
    field_simp [hq₀_posR.ne']
  rw [h1, abs_div, abs_of_pos hq₀_posR]
  calc |(q₀ : ℝ) * β - (a₀ : ℝ)| / (q₀ : ℝ)
      ≤ (1 / (Q : ℝ)) / (q₀ : ℝ) := div_le_div_of_nonneg_right hbound₀ hq₀_posR.le
    _ = 1 / ((q₀ : ℝ) * (Q : ℝ)) := by ring
    _ ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith

lemma inv_le_log_succ_div {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) / (m : ℝ) ≤ Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : 1 ≤ m - 1 := by omega
    exact_mod_cast this
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hm1 hm0)
  rw [Real.log_div hm1.ne' hm0.ne'] at hlog
  rw [hcast] at hlog ⊢
  have hsub : ((m : ℝ) - 1) / (m : ℝ) - 1 = -(1 / (m : ℝ)) := by
    field_simp
    ring
  linarith

lemma sum_inv_Icc_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (m : ℝ) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hemp : Finset.Icc (a + 1) a = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp]
    simp
  | succ b hab ih =>
    have hsplit : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : b + 1 ∉ Finset.Icc (a + 1) b := by
      simp [Finset.mem_Icc]
    rw [hsplit, Finset.sum_insert hnotmem]
    have hstep := inv_le_log_succ_div (m := b + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    linarith

lemma log_le_two_sqrt_sub_two {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x - 2 := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos hsq
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]
    ring
  linarith

lemma sum_inv_Icc_one_le {q : ℕ} (hq : 1 ≤ q) :
    ∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / (k : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
  have hsplit : Finset.Icc 1 q = insert 1 (Finset.Icc 2 q) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 q := by simp [Finset.mem_Icc]
  rw [hsplit, Finset.sum_insert hnotmem]
  have hlog := sum_inv_Icc_le_log (a := 1) (b := q) le_rfl hq
  simp only [Nat.cast_one, Real.log_one, sub_zero, div_one] at hlog ⊢
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h2 := log_le_two_sqrt_sub_two hq0
  linarith

/- Section 4: Weyl's inequality for quadratic exponential sums -/

lemma weyl_sq_bound (θ : ℝ) (H : ℕ) :
    ‖∑ h ∈ Finset.Icc 1 H, e (θ * ((h : ℝ) ^ 2))‖ ^ 2 ≤
      (H : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 (H - 1),
        ‖∑ m ∈ Finset.range (H - d), e ((2 * θ * (d : ℝ)) * (m : ℝ))‖ := by
  set S : ℂ := ∑ h ∈ Finset.Icc 1 H, e (θ * ((h : ℝ) ^ 2))
  have hSsq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
    rw [Complex.mul_conj, Complex.sq_norm]
  have hexpand : S * starRingEnd ℂ S =
      ∑ p ∈ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H),
        e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2))) := by
    simp only [S, map_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← e_neg, ← e_add]
    congr 1
    ring
  let P := (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)
  let P_eq := P.filter (fun p => p.1 = p.2)
  let P_gt := P.filter (fun p => p.2 < p.1)
  let P_lt := P.filter (fun p => p.1 < p.2)
  have hpart : S * starRingEnd ℂ S =
      (∑ p ∈ P_eq, e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2)))) +
      (∑ p ∈ P_gt, e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2)))) +
      (∑ p ∈ P_lt, e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2)))) := by
    rw [hexpand]
    change ∑ p ∈ P, e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2))) = _
    have h1 : P = P_eq ∪ (P_gt ∪ P_lt) := by
      ext ⟨a, b⟩
      simp only [P, P_eq, P_gt, P_lt, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp; rcases lt_trichotomy a b with h | h | h
        · right; right; exact ⟨hp, h⟩
        · left; exact ⟨hp, h⟩
        · right; left; exact ⟨hp, h⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hd1 : Disjoint P_eq (P_gt ∪ P_lt) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [P_eq, P_gt, P_lt, Finset.mem_union, Finset.mem_filter] at h1 h2
      omega
    have hd2 : Disjoint P_gt P_lt := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [P_gt, P_lt, Finset.mem_filter] at h1 h2
      omega
    rw [h1, Finset.sum_union hd1, Finset.sum_union hd2, add_assoc]
  have hdiag : (∑ p ∈ P_eq, e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2)))) = (H : ℂ) := by
    have hbij : ∑ p ∈ P_eq, e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2))) =
        ∑ _h ∈ Finset.Icc 1 H, (1 : ℂ) := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [P_eq, P, Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.1
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [P_eq, Finset.mem_filter] at hp₁ hp₂
        ext
        · exact heq
        · omega
      · intro h hh
        refine ⟨(h, h), ?_, rfl⟩
        simp [P_eq, P, hh]
      · intro p hp
        simp only [P_eq, Finset.mem_filter] at hp
        simp [hp.2, e_zero]
    rw [hbij]
    simp [Nat.card_Icc]
  have hlt_eq_gt : ‖∑ p ∈ P_lt, e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2)))‖ =
      ‖∑ p ∈ P_gt, e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2)))‖ := by
    have hconj : (∑ p ∈ P_lt, e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2)))) =
        starRingEnd ℂ (∑ p ∈ P_gt, e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2)))) := by
      rw [map_sum]
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [P_lt, P_gt, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
        simp at heq
        exact Prod.ext heq.2 heq.1
      · intro p hp
        refine ⟨(p.2, p.1), ?_, by simp⟩
        simp only [P_lt, P_gt, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p _
        rw [← e_neg]
        congr 1
        ring
    rw [hconj, Complex.norm_conj]
  have hgt_bound : ‖∑ p ∈ P_gt, e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2)))‖ ≤
      ∑ d ∈ Finset.Icc 1 (H - 1),
        ‖∑ m ∈ Finset.range (H - d), e ((2 * θ * (d : ℝ)) * (m : ℝ))‖ := by
    have hrew : (∑ p ∈ P_gt, e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2)))) =
        ∑ d ∈ Finset.Icc 1 (H - 1),
          ∑ m ∈ Finset.range (H - d),
            e (θ * ((((m + 1 + d : ℕ) : ℝ) ^ 2) - (((m + 1 : ℕ) : ℝ) ^ 2))) := by
      have hsig : ∑ d ∈ Finset.Icc 1 (H - 1),
          ∑ m ∈ Finset.range (H - d),
            e (θ * ((((m + 1 + d : ℕ) : ℝ) ^ 2) - (((m + 1 : ℕ) : ℝ) ^ 2))) =
          ∑ x ∈ (Finset.Icc 1 (H - 1)).sigma (fun d => Finset.range (H - d)),
            e (θ * ((((x.2 + 1 + x.1 : ℕ) : ℝ) ^ 2) - (((x.2 + 1 : ℕ) : ℝ) ^ 2))) :=
        (Finset.sum_sigma (Finset.Icc 1 (H - 1)) (fun d => Finset.range (H - d))
          (fun p => e (θ * ((((p.2 + 1 + p.1 : ℕ) : ℝ) ^ 2) - (((p.2 + 1 : ℕ) : ℝ) ^ 2))))).symm
      rw [hsig]
      refine Finset.sum_bij (fun p _ => ⟨p.1 - p.2, p.2 - 1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [P_gt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [P_gt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        ext <;> omega
      · intro ⟨d, m⟩ hdm
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hdm
        refine ⟨(m + 1 + d, m + 1), ?_, ?_⟩
        · simp only [P_gt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          omega
        · simp only [Sigma.mk.inj_iff, heq_eq_eq]
          omega
      · intro p hp
        simp only [P_gt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        have h1 : p.2 - 1 + 1 = p.2 := by omega
        have h2 : p.2 - 1 + 1 + (p.1 - p.2) = p.1 := by omega
        dsimp only
        rw [h2, h1]
    rw [hrew]
    calc ‖∑ d ∈ Finset.Icc 1 (H - 1),
            ∑ m ∈ Finset.range (H - d),
              e (θ * ((((m + 1 + d : ℕ) : ℝ) ^ 2) - (((m + 1 : ℕ) : ℝ) ^ 2)))‖
        ≤ ∑ d ∈ Finset.Icc 1 (H - 1),
            ‖∑ m ∈ Finset.range (H - d),
              e (θ * ((((m + 1 + d : ℕ) : ℝ) ^ 2) - (((m + 1 : ℕ) : ℝ) ^ 2)))‖ := norm_sum_le _ _
      _ = ∑ d ∈ Finset.Icc 1 (H - 1),
            ‖∑ m ∈ Finset.range (H - d), e ((2 * θ * (d : ℝ)) * (m : ℝ))‖ := by
          refine Finset.sum_congr rfl fun d _ => ?_
          have hfact : (∑ m ∈ Finset.range (H - d),
              e (θ * ((((m + 1 + d : ℕ) : ℝ) ^ 2) - (((m + 1 : ℕ) : ℝ) ^ 2)))) =
              e (θ * ((d : ℝ) ^ 2 + 2 * (d : ℝ))) *
                ∑ m ∈ Finset.range (H - d), e ((2 * θ * (d : ℝ)) * (m : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← e_add]
            congr 1
            push_cast
            ring
          rw [hfact, norm_mul, norm_e, one_mul]
  have hnorm_sq : ‖S‖ ^ 2 = ‖S * starRingEnd ℂ S‖ := by
    rw [← hSsq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  rw [hnorm_sq, hpart, hdiag]
  calc ‖(H : ℂ) + (∑ p ∈ P_gt, e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2)))) +
          (∑ p ∈ P_lt, e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2))))‖
      ≤ ‖(H : ℂ) + (∑ p ∈ P_gt, e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2))))‖ +
          ‖∑ p ∈ P_lt, e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2)))‖ := norm_add_le _ _
    _ ≤ ‖(H : ℂ)‖ + ‖∑ p ∈ P_gt, e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2)))‖ +
          ‖∑ p ∈ P_lt, e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2)))‖ := by
        gcongr; exact norm_add_le _ _
    _ = (H : ℝ) + 2 * ‖∑ p ∈ P_gt, e (θ * (((p.1 : ℝ) ^ 2) - ((p.2 : ℝ) ^ 2)))‖ := by
        rw [Complex.norm_natCast, hlt_eq_gt]; ring
    _ ≤ (H : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 (H - 1),
          ‖∑ m ∈ Finset.range (H - d), e ((2 * θ * (d : ℝ)) * (m : ℝ))‖ := by
        gcongr

lemma isCoprime_nat_int_of_coprime {a : ℤ} {q : ℕ} (hcop : Nat.Coprime a.natAbs q) :
    IsCoprime (q : ℤ) a := by
  have h1 : IsCoprime (a.natAbs : ℤ) (q : ℤ) := hcop.isCoprime
  rcases Int.natAbs_eq a with ha | ha
  · rw [← ha] at h1; exact h1.symm
  · have h2 : IsCoprime (-a) (q : ℤ) := by
      have : (a.natAbs : ℤ) = -a := by omega
      rwa [← this]
    exact (by simpa using h2.neg_left : IsCoprime a (q : ℤ)).symm

lemma sum_min_inv_bound {q : ℕ} (hq : 1 ≤ q) :
    ∑ j ∈ Finset.Ico 1 q, (q : ℝ) / ((min j (q - j) : ℕ) : ℝ) ≤
      2 * ∑ k ∈ Finset.Icc 1 q, (q : ℝ) / (k : ℝ) := by
  let S₁ := (Finset.Ico 1 q).filter (fun j => j ≤ q - j)
  let S₂ := (Finset.Ico 1 q).filter (fun j => ¬ (j ≤ q - j))
  have hsplit : ∑ j ∈ Finset.Ico 1 q, (q : ℝ) / ((min j (q - j) : ℕ) : ℝ) =
      (∑ j ∈ S₁, (q : ℝ) / ((min j (q - j) : ℕ) : ℝ)) +
      (∑ j ∈ S₂, (q : ℝ) / ((min j (q - j) : ℕ) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 q) (fun j => j ≤ q - j) _).symm
  rw [hsplit]
  have h1 : ∑ j ∈ S₁, (q : ℝ) / ((min j (q - j) : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 q, (q : ℝ) / (k : ℝ) := by
    have heq : ∑ j ∈ S₁, (q : ℝ) / ((min j (q - j) : ℕ) : ℝ) = ∑ j ∈ S₁, (q : ℝ) / (j : ℝ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle : j ≤ q - j := (Finset.mem_filter.mp hj).2
      rw [min_eq_left hle]
    rw [heq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      have hj' := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_Icc.mpr ⟨hj'.1, hj'.2.le⟩
    · intro k _ _; positivity
  have h2 : ∑ j ∈ S₂, (q : ℝ) / ((min j (q - j) : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 q, (q : ℝ) / (k : ℝ) := by
    have heq : ∑ j ∈ S₂, (q : ℝ) / ((min j (q - j) : ℕ) : ℝ) =
        ∑ k ∈ S₂.image (fun j => q - j), (q : ℝ) / (k : ℝ) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hgt : q - j ≤ j := by
          have := (Finset.mem_filter.mp hj).2; omega
        rw [min_eq_right hgt]
      · intro j₁ hj₁ j₂ hj₂ hsub
        dsimp only at hsub
        have h1' := Finset.mem_Ico.mp (Finset.mem_filter.mp hj₁).1
        have h2' := Finset.mem_Ico.mp (Finset.mem_filter.mp hj₂).1
        omega
    rw [heq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      have hj' := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k _ _; positivity
  linarith

/-- Pointwise geometric sum bound for `d` not divisible by `q` when `|β - a/q| ≤ 1/(4qH)`. -/
lemma weyl_nondiv_term_bound {β : ℝ} {H q : ℕ} {a : ℤ}
    (hH1 : 1 ≤ H) (hq1 : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (hδ : |β - (a : ℝ) / (q : ℝ)| ≤ 1 / (4 * (q : ℝ) * (H : ℝ)))
    {d : ℕ} (hd : d ∈ Finset.Icc 1 (H - 1)) (hr : d % q ≠ 0) :
    let j := ((a * ((d % q : ℕ) : ℤ)) % (q : ℤ)).toNat
    1 ≤ j ∧ j < q ∧
    ‖∑ m ∈ Finset.range (H - d), e ((β * (d : ℝ)) * (m : ℝ))‖ ≤
      (q : ℝ) / ((min j (q - j) : ℕ) : ℝ) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hd_lt : d < H := by have := (Finset.mem_Icc.mp hd).2; omega
  set r := d % q
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
  have hrq : r < q := Nat.mod_lt d hq1
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq1
  set rem : ℤ := (a * (r : ℤ)) % (q : ℤ)
  have hrem0 : 0 ≤ rem := Int.emod_nonneg _ hqZ.ne'
  have hremq : rem < (q : ℤ) := Int.emod_lt_of_pos _ hqZ
  have hrem_ne : rem ≠ 0 := by
    intro h0
    have hdvd : (q : ℤ) ∣ a * (r : ℤ) := Int.dvd_of_emod_eq_zero h0
    have hdvd_r : (q : ℤ) ∣ (r : ℤ) := (isCoprime_nat_int_of_coprime hcop).dvd_of_dvd_mul_left hdvd
    have hdvd_rN : q ∣ r := Int.ofNat_dvd.mp hdvd_r
    have := Nat.le_of_dvd hr1 hdvd_rN
    omega
  set j : ℕ := rem.toNat
  have hj_cast : (j : ℤ) = rem := Int.toNat_of_nonneg hrem0
  have hj1 : 1 ≤ j := by omega
  have hjq : j < q := by omega
  refine ⟨hj1, hjq, ?_⟩
  have hdiv_eq : (a : ℝ) / (q : ℝ) * (d : ℝ) =
      ((a * (d / q : ℕ) + (a * (r : ℤ)) / (q : ℤ) : ℤ) : ℝ) + (j : ℝ) / (q : ℝ) := by
    have hd_eq : (d : ℤ) = (q : ℤ) * (d / q : ℕ) + (r : ℤ) := by
      have h1 := Nat.div_add_mod d q
      have h2 : (q : ℤ) * (d / q : ℕ) + (r : ℤ) = (d : ℤ) := by exact_mod_cast h1
      exact h2.symm
    have har_eq : a * (r : ℤ) = (q : ℤ) * ((a * (r : ℤ)) / (q : ℤ)) + (j : ℤ) := by
      rw [hj_cast]
      exact (Int.mul_ediv_add_emod (a * (r : ℤ)) (q : ℤ)).symm
    have had_eq : a * (d : ℤ) = (q : ℤ) * (a * (d / q : ℕ) + (a * (r : ℤ)) / (q : ℤ)) + (j : ℤ) := by
      calc a * (d : ℤ) = a * ((q : ℤ) * (d / q : ℕ) + (r : ℤ)) := by rw [hd_eq]
        _ = (q : ℤ) * (a * (d / q : ℕ)) + a * (r : ℤ) := by ring
        _ = (q : ℤ) * (a * (d / q : ℕ)) + ((q : ℤ) * ((a * (r : ℤ)) / (q : ℤ)) + (j : ℤ)) := by
            rw [← har_eq]
        _ = (q : ℤ) * (a * (d / q : ℕ) + (a * (r : ℤ)) / (q : ℤ)) + (j : ℤ) := by ring
    have hadR : (a : ℝ) * (d : ℝ) =
        (q : ℝ) * ((a * (d / q : ℕ) + (a * (r : ℤ)) / (q : ℤ) : ℤ) : ℝ) + (j : ℝ) := by
      exact_mod_cast had_eq
    field_simp [hqpos.ne']
    linarith
  have hdist_rat : distZ ((a : ℝ) / (q : ℝ) * (d : ℝ)) = ((min j (q - j) : ℕ) : ℝ) / (q : ℝ) := by
    rw [hdiv_eq, add_comm, distZ_add_int]
    have hj0 : 0 ≤ (j : ℝ) / (q : ℝ) := by positivity
    have hjle1 : (j : ℝ) / (q : ℝ) ≤ 1 := by
      rw [div_le_one hqpos]; exact_mod_cast hjq.le
    rw [distZ_eq_min_of_mem_Icc hj0 hjle1]
    have h1sub : 1 - (j : ℝ) / (q : ℝ) = ((q - j : ℕ) : ℝ) / (q : ℝ) := by
      rw [Nat.cast_sub hjq.le]; field_simp [hqpos.ne']
    rw [h1sub]
    rcases le_total j (q - j) with hle | hle
    · rw [min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast hle) hqpos.le)]
    · rw [min_eq_right hle, min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast hle) hqpos.le)]
  set δ : ℝ := β - (a : ℝ) / (q : ℝ)
  have hδd : |δ * (d : ℝ)| ≤ 1 / (4 * (q : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))]
    have hdH : (d : ℝ) ≤ (H : ℝ) := by exact_mod_cast hd_lt.le
    calc |δ| * (d : ℝ) ≤ (1 / (4 * (q : ℝ) * (H : ℝ))) * (H : ℝ) := by gcongr
      _ = 1 / (4 * (q : ℝ)) := by field_simp [hqpos.ne', hHpos.ne']
  have hmin_ge1 : (1 : ℝ) ≤ ((min j (q - j) : ℕ) : ℝ) := by
    have : 1 ≤ min j (q - j) := by omega
    exact_mod_cast this
  have hdist_βd : ((min j (q - j) : ℕ) : ℝ) / (2 * (q : ℝ)) ≤ distZ (β * (d : ℝ)) := by
    have hβd : β * (d : ℝ) = (a : ℝ) / (q : ℝ) * (d : ℝ) + δ * (d : ℝ) := by simp [δ]; ring
    rw [hβd]
    have hge := distZ_add_ge_sub ((a : ℝ) / (q : ℝ) * (d : ℝ)) (δ * (d : ℝ))
    rw [hdist_rat] at hge
    have h4 : (1 : ℝ) / (4 * (q : ℝ)) ≤ ((min j (q - j) : ℕ) : ℝ) / (2 * (q : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hhalf : ((min j (q - j) : ℕ) : ℝ) / (q : ℝ) - ((min j (q - j) : ℕ) : ℝ) / (2 * (q : ℝ)) =
        ((min j (q - j) : ℕ) : ℝ) / (2 * (q : ℝ)) := by ring
    linarith
  have hdist_pos : 0 < distZ (β * (d : ℝ)) := lt_of_lt_of_le (by positivity) hdist_βd
  calc ‖∑ m ∈ Finset.range (H - d), e ((β * (d : ℝ)) * (m : ℝ))‖
      ≤ 1 / (2 * distZ (β * (d : ℝ))) := geom_sum_e_le_inv (H - d) hdist_pos
    _ ≤ 1 / (2 * (((min j (q - j) : ℕ) : ℝ) / (2 * (q : ℝ)))) := by
        apply one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = (q : ℝ) / ((min j (q - j) : ℕ) : ℝ) := by
        field_simp [hqpos.ne', (show (0 : ℝ) < ((min j (q - j) : ℕ) : ℝ) by linarith).ne']

/-- Phase 1 of Weyl's inequality: upper bound `∑_{d=1}^{H-1} G(H-d, β d) ≤ H² / q + 40 H √H`. -/
lemma weyl_phase1_sum_bound {β : ℝ} {H q : ℕ} {a : ℤ}
    (hH1 : 1 ≤ H) (hq1 : 1 ≤ q) (hq4H : q ≤ 4 * H) (hcop : Nat.Coprime a.natAbs q)
    (hδ : |β - (a : ℝ) / (q : ℝ)| ≤ 1 / (4 * (q : ℝ) * (H : ℝ))) :
    ∑ d ∈ Finset.Icc 1 (H - 1),
      ‖∑ m ∈ Finset.range (H - d), e ((β * (d : ℝ)) * (m : ℝ))‖ ≤
    (H : ℝ) ^ 2 / (q : ℝ) + 40 * (H : ℝ) * Real.sqrt (H : ℝ) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  let D_div := (Finset.Icc 1 (H - 1)).filter (fun d => d % q = 0)
  let D_ndiv := (Finset.Icc 1 (H - 1)).filter (fun d => d % q ≠ 0)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (H - 1)) (fun d => d % q = 0)]
  -- 1. Multiples of q
  have hdiv_card : (D_div.card : ℝ) ≤ (H : ℝ) / (q : ℝ) := by
    have hsub : D_div ⊆ (Finset.Icc 1 ((H - 1) / q)).image (fun m => m * q) := by
      intro d hd
      simp only [D_div, Finset.mem_filter, Finset.mem_Icc] at hd
      rw [Finset.mem_image]
      have hdm := Nat.div_add_mod d q
      rw [hd.2, add_zero] at hdm
      refine ⟨d / q, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hd.1.2⟩, ?_⟩
      · exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hdm; omega)
      · linarith
    have hle : D_div.card ≤ (H - 1) / q := by
      calc D_div.card ≤ ((Finset.Icc 1 ((H - 1) / q)).image (fun m => m * q)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 ((H - 1) / q)).card := Finset.card_image_le
        _ = (H - 1) / q := by simp [Nat.card_Icc]
    have hmul : ((H - 1) / q) * q ≤ H := (Nat.div_mul_le_self (H - 1) q).trans (Nat.sub_le H 1)
    rw [le_div_iff₀ hqpos]
    have hleR : (D_div.card : ℝ) ≤ ((H - 1) / q : ℕ) := by exact_mod_cast hle
    have hmulR : (((H - 1) / q : ℕ) : ℝ) * (q : ℝ) ≤ (H : ℝ) := by exact_mod_cast hmul
    nlinarith
  have hdiv_sum : ∑ d ∈ D_div, ‖∑ m ∈ Finset.range (H - d), e ((β * (d : ℝ)) * (m : ℝ))‖ ≤
      (H : ℝ) ^ 2 / (q : ℝ) := by
    calc ∑ d ∈ D_div, ‖∑ m ∈ Finset.range (H - d), e ((β * (d : ℝ)) * (m : ℝ))‖
        ≤ ∑ _d ∈ D_div, (H : ℝ) := Finset.sum_le_sum fun d _ =>
            (geom_sum_e_le_card (H - d) _).trans (by exact_mod_cast Nat.sub_le H d)
      _ = (D_div.card : ℝ) * (H : ℝ) := by simp
      _ ≤ ((H : ℝ) / (q : ℝ)) * (H : ℝ) := by gcongr
      _ = (H : ℝ) ^ 2 / (q : ℝ) := by ring
  -- 2. Non-multiples of q grouped into disjoint blocks by m = d / q
  have hgroup : ∑ d ∈ D_ndiv, ‖∑ k ∈ Finset.range (H - d), e ((β * (d : ℝ)) * (k : ℝ))‖ =
      ∑ m ∈ Finset.range (H / q + 1),
        ∑ d ∈ D_ndiv.filter (fun d => d / q = m),
          ‖∑ k ∈ Finset.range (H - d), e ((β * (d : ℝ)) * (k : ℝ))‖ := by
    have heq_set : D_ndiv = (Finset.range (H / q + 1)).biUnion
        (fun m => D_ndiv.filter (fun d => d / q = m)) := by
      ext d
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hd
        have hdH : d ≤ H := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2; omega
        exact ⟨d / q, Nat.lt_succ_of_le (Nat.div_le_div_right hdH), hd, rfl⟩
      · rintro ⟨_, _, hd, _⟩; exact hd
    have hdisj : Set.PairwiseDisjoint (Finset.range (H / q + 1) : Set ℕ)
        (fun m => D_ndiv.filter (fun d => d / q = m)) := by
      intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro d h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      exact hne (by omega)
    conv_lhs => rw [heq_set]
    exact Finset.sum_biUnion hdisj
  have hblock : ∀ m ∈ Finset.range (H / q + 1),
      ∑ d ∈ D_ndiv.filter (fun d => d / q = m),
        ‖∑ k ∈ Finset.range (H - d), e ((β * (d : ℝ)) * (k : ℝ))‖ ≤
      4 * (q : ℝ) * Real.sqrt (q : ℝ) := by
    intro m _
    let fJ : ℕ → ℕ := fun d => ((a * ((d % q : ℕ) : ℤ)) % (q : ℤ)).toNat
    have hinj : Set.InjOn fJ (D_ndiv.filter (fun d => d / q = m) : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, D_ndiv] at hd₁ hd₂
      have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq1
      have h01 : 0 ≤ (a * ((d₁ % q : ℕ) : ℤ)) % (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
      have h02 : 0 ≤ (a * ((d₂ % q : ℕ) : ℤ)) % (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
      have hmod : (a * ((d₁ % q : ℕ) : ℤ)) % (q : ℤ) = (a * ((d₂ % q : ℕ) : ℤ)) % (q : ℤ) := by
        have := congrArg (fun n : ℕ => (n : ℤ)) heq
        simpa only [fJ, Int.toNat_of_nonneg h01, Int.toNat_of_nonneg h02] using this
      have hdvd : (q : ℤ) ∣ a * (((d₁ % q : ℕ) : ℤ) - ((d₂ % q : ℕ) : ℤ)) := by
        refine ⟨(a * ((d₁ % q : ℕ) : ℤ)) / (q : ℤ) - (a * ((d₂ % q : ℕ) : ℤ)) / (q : ℤ), ?_⟩
        have h1 := Int.mul_ediv_add_emod (a * ((d₁ % q : ℕ) : ℤ)) (q : ℤ)
        have h2 := Int.mul_ediv_add_emod (a * ((d₂ % q : ℕ) : ℤ)) (q : ℤ)
        rw [mul_sub]
        linarith
      have hdvd_diff : (q : ℤ) ∣ (((d₁ % q : ℕ) : ℤ) - ((d₂ % q : ℕ) : ℤ)) :=
        (isCoprime_nat_int_of_coprime hcop).dvd_of_dvd_mul_left hdvd
      have hr1 : d₁ % q < q := Nat.mod_lt d₁ hq1
      have hr2 : d₂ % q < q := Nat.mod_lt d₂ hq1
      have hrem_eq : d₁ % q = d₂ % q := by
        obtain ⟨t, ht⟩ := hdvd_diff
        have hlt1 : -((q : ℤ)) < ((d₁ % q : ℕ) : ℤ) - ((d₂ % q : ℕ) : ℤ) := by omega
        have hlt2 : ((d₁ % q : ℕ) : ℤ) - ((d₂ % q : ℕ) : ℤ) < (q : ℤ) := by omega
        have ht0 : t = 0 := by nlinarith
        rw [ht0, mul_zero] at ht
        omega
      have h1 := Nat.div_add_mod d₁ q
      have h2 := Nat.div_add_mod d₂ q
      rw [hd₁.2, hrem_eq] at h1
      rw [hd₂.2] at h2
      linarith
    calc ∑ d ∈ D_ndiv.filter (fun d => d / q = m),
            ‖∑ k ∈ Finset.range (H - d), e ((β * (d : ℝ)) * (k : ℝ))‖
        ≤ ∑ d ∈ D_ndiv.filter (fun d => d / q = m), (q : ℝ) / ((min (fJ d) (q - fJ d) : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd' := Finset.mem_filter.mp hd
          have hd'' := Finset.mem_filter.mp hd'.1
          exact (weyl_nondiv_term_bound hH1 hq1 hcop hδ hd''.1 hd''.2).2.2
      _ = ∑ j ∈ (D_ndiv.filter (fun d => d / q = m)).image fJ,
            (q : ℝ) / ((min j (q - j) : ℕ) : ℝ) :=
          (Finset.sum_image (f := fun j => (q : ℝ) / ((min j (q - j) : ℕ) : ℝ)) hinj).symm
      _ ≤ ∑ j ∈ Finset.Ico 1 q, (q : ℝ) / ((min j (q - j) : ℕ) : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
            have hd' := Finset.mem_filter.mp hd
            have hd'' := Finset.mem_filter.mp hd'.1
            have hb := weyl_nondiv_term_bound hH1 hq1 hcop hδ hd''.1 hd''.2
            exact Finset.mem_Ico.mpr ⟨hb.1, hb.2.1⟩
          · intro j _ _; positivity
      _ ≤ 2 * ∑ k ∈ Finset.Icc 1 q, (q : ℝ) / (k : ℝ) := sum_min_inv_bound hq1
      _ = 2 * (q : ℝ) * ∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / (k : ℝ) := by
          rw [mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 2 * (q : ℝ) * (2 * Real.sqrt (q : ℝ)) := by
          gcongr; exact sum_inv_Icc_one_le hq1
      _ = 4 * (q : ℝ) * Real.sqrt (q : ℝ) := by ring
  have hcard_blocks : ((H / q + 1 : ℕ) : ℝ) * (q : ℝ) ≤ (H : ℝ) + (q : ℝ) := by
    have hmul : (H / q) * q ≤ H := Nat.div_mul_le_self H q
    have hmulR : ((H / q : ℕ) : ℝ) * (q : ℝ) ≤ (H : ℝ) := by exact_mod_cast hmul
    push_cast; linarith
  have hq4HR : (q : ℝ) ≤ 4 * (H : ℝ) := by exact_mod_cast hq4H
  have hsqrtq : Real.sqrt (q : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hq4HR
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at h1
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h4] at h1
  have hndiv_sum : ∑ d ∈ D_ndiv, ‖∑ k ∈ Finset.range (H - d), e ((β * (d : ℝ)) * (k : ℝ))‖ ≤
      40 * (H : ℝ) * Real.sqrt (H : ℝ) := by
    rw [hgroup]
    calc ∑ m ∈ Finset.range (H / q + 1),
            ∑ d ∈ D_ndiv.filter (fun d => d / q = m),
              ‖∑ k ∈ Finset.range (H - d), e ((β * (d : ℝ)) * (k : ℝ))‖
        ≤ ∑ _m ∈ Finset.range (H / q + 1), (4 * (q : ℝ) * Real.sqrt (q : ℝ)) :=
          Finset.sum_le_sum hblock
      _ = ((H / q + 1 : ℕ) : ℝ) * (q : ℝ) * (4 * Real.sqrt (q : ℝ)) := by
          simp [Finset.sum_const]; ring
      _ ≤ ((H : ℝ) + (q : ℝ)) * (4 * Real.sqrt (q : ℝ)) := by gcongr
      _ ≤ ((H : ℝ) + 4 * (H : ℝ)) * (4 * (2 * Real.sqrt (H : ℝ))) := by gcongr
      _ = 40 * (H : ℝ) * Real.sqrt (H : ℝ) := by ring
  linarith

/-- Phase 2 of Weyl's inequality: when `|δ| * H² > 1`, bound the multiples-of-`q` sum by `2 H² / √(|δ| H²)`. -/
lemma weyl_phase2_sum_bound {β : ℝ} {H q : ℕ} {a : ℤ}
    (hH1 : 1 ≤ H) (hq1 : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (hδ : |β - (a : ℝ) / (q : ℝ)| ≤ 1 / (4 * (q : ℝ) * (H : ℝ)))
    (hX1 : 1 < |β - (a : ℝ) / (q : ℝ)| * (H : ℝ) ^ 2) :
    ∑ d ∈ Finset.Icc 1 (H - 1),
      ‖∑ m ∈ Finset.range (H - d), e ((β * (d : ℝ)) * (m : ℝ))‖ ≤
    (H : ℝ) * (q : ℝ) + 2 * (H : ℝ) ^ 2 / Real.sqrt (|β - (a : ℝ) / (q : ℝ)| * (H : ℝ) ^ 2) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  set δ : ℝ := β - (a : ℝ) / (q : ℝ)
  set X : ℝ := |δ| * (H : ℝ) ^ 2
  have hδpos : 0 < |δ| := by
    by_contra h0
    have : |δ| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
    simp [X, this] at hX1
    linarith
  let D_div := (Finset.Icc 1 (H - 1)).filter (fun d => d % q = 0)
  let D_ndiv := (Finset.Icc 1 (H - 1)).filter (fun d => d % q ≠ 0)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (H - 1)) (fun d => d % q = 0)]
  -- 1. Non-multiples: coarsely ≤ H * q
  have hndiv_coarse :
      ∑ d ∈ D_ndiv, ‖∑ m ∈ Finset.range (H - d), e ((β * (d : ℝ)) * (m : ℝ))‖ ≤ (H : ℝ) * (q : ℝ) := by
    calc ∑ d ∈ D_ndiv, ‖∑ m ∈ Finset.range (H - d), e ((β * (d : ℝ)) * (m : ℝ))‖
        ≤ ∑ _d ∈ D_ndiv, (q : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd' := Finset.mem_filter.mp hd
          have hb := weyl_nondiv_term_bound hH1 hq1 hcop hδ hd'.1 hd'.2
          set j := ((a * ((d % q : ℕ) : ℤ)) % (q : ℤ)).toNat
          have hmin1 : (1 : ℝ) ≤ ((min j (q - j) : ℕ) : ℝ) := by
            have : 1 ≤ min j (q - j) := by omega
            exact_mod_cast this
          calc ‖∑ m ∈ Finset.range (H - d), e ((β * (d : ℝ)) * (m : ℝ))‖
              ≤ (q : ℝ) / ((min j (q - j) : ℕ) : ℝ) := hb.2.2
            _ ≤ (q : ℝ) / 1 := div_le_div_of_nonneg_left hqpos.le zero_lt_one hmin1
            _ = (q : ℝ) := div_one _
      _ = (D_ndiv.card : ℝ) * (q : ℝ) := by simp
      _ ≤ (H : ℝ) * (q : ℝ) := by
          gcongr
          have hle : D_ndiv.card ≤ (Finset.Icc 1 (H - 1)).card := Finset.card_filter_le _ _
          have hc : (Finset.Icc 1 (H - 1)).card ≤ H := by simp [Nat.card_Icc]
          exact_mod_cast hle.trans hc
  -- 2. Multiples of q: reindex d = m * q, 1 ≤ m ≤ M_max = (H - 1) / q
  set M_max : ℕ := (H - 1) / q
  have hdiv_reindex :
      ∑ d ∈ D_div, ‖∑ k ∈ Finset.range (H - d), e ((β * (d : ℝ)) * (k : ℝ))‖ =
      ∑ m ∈ Finset.Icc 1 M_max,
        ‖∑ k ∈ Finset.range (H - m * q), e ((β * ((m * q : ℕ) : ℝ)) * (k : ℝ))‖ := by
    symm
    refine Finset.sum_bij (fun m _ => m * q) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      simp only [D_div, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨le_trans hm.1 (Nat.le_mul_of_pos_right m hq1),
        (Nat.mul_le_mul_right q hm.2).trans (Nat.div_mul_le_self (H - 1) q)⟩, Nat.mul_mod_left m q⟩
    · intro m₁ _ m₂ _ heq
      exact Nat.eq_of_mul_eq_mul_right hq1 heq
    · intro d hd
      simp only [D_div, Finset.mem_filter, Finset.mem_Icc] at hd
      have hdm := Nat.div_add_mod d q
      rw [hd.2, add_zero] at hdm
      refine ⟨d / q, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hd.1.2⟩, by linarith⟩
      exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hdm; omega)
    · intro _ _; rfl
  have hdist_mul : ∀ m ∈ Finset.Icc 1 M_max,
      distZ (β * ((m * q : ℕ) : ℝ)) = |δ| * (q : ℝ) * (m : ℝ) := by
    intro m hm
    have hm_le : m * q ≤ H :=
      ((Nat.mul_le_mul_right q (Finset.mem_Icc.mp hm).2).trans
        (Nat.div_mul_le_self (H - 1) q)).trans (Nat.sub_le H 1)
    have hrew : β * ((m * q : ℕ) : ℝ) = δ * ((m * q : ℕ) : ℝ) + ((a * (m : ℤ) : ℤ) : ℝ) := by
      simp only [δ]; push_cast; field_simp [hqpos.ne']; ring
    rw [hrew, distZ_add_int]
    have habs : |δ * ((m * q : ℕ) : ℝ)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (m * q) : (0 : ℝ) ≤ ((m * q : ℕ) : ℝ))]
      have hmqH : ((m * q : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hm_le
      calc |δ| * ((m * q : ℕ) : ℝ) ≤ (1 / (4 * (q : ℝ) * (H : ℝ))) * (H : ℝ) := by gcongr
        _ = 1 / (4 * (q : ℝ)) := by field_simp [hqpos.ne', hHpos.ne']
        _ ≤ 1 / 4 := by
            have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        _ ≤ 1 / 2 := by norm_num
    rw [distZ_eq_abs_of_abs_le_half habs, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (m * q) : (0 : ℝ) ≤ ((m * q : ℕ) : ℝ))]
    push_cast; ring
  set K : ℕ := Nat.floor (1 / (2 * |δ| * (q : ℝ) * (H : ℝ)))
  have hK2 : 2 ≤ K := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity)]
    have h1 : |δ| * (4 * (q : ℝ) * (H : ℝ)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hδ
    push_cast
    linarith
  have hK_le : (K : ℝ) ≤ 1 / (2 * |δ| * (q : ℝ) * (H : ℝ)) := Nat.floor_le (by positivity)
  have hK_ge : (H : ℝ) / (4 * (q : ℝ) * X) ≤ (K : ℝ) := by
    have hlt : 1 / (2 * |δ| * (q : ℝ) * (H : ℝ)) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2K : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
      linarith
    have heq : (H : ℝ) / (4 * (q : ℝ) * X) = (1 / 2) * (1 / (2 * |δ| * (q : ℝ) * (H : ℝ))) := by
      simp only [X]; field_simp [hδpos.ne', hqpos.ne', hHpos.ne']; ring
    linarith
  have hdiv_bound :
      ∑ m ∈ Finset.Icc 1 M_max,
        ‖∑ k ∈ Finset.range (H - m * q), e ((β * ((m * q : ℕ) : ℝ)) * (k : ℝ))‖ ≤
      2 * (H : ℝ) ^ 2 / Real.sqrt X := by
    let M_lo := (Finset.Icc 1 M_max).filter (fun m => m ≤ K)
    let M_hi := (Finset.Icc 1 M_max).filter (fun m => ¬ m ≤ K)
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M_max) (fun m => m ≤ K)]
    have hlo : ∑ m ∈ M_lo,
        ‖∑ k ∈ Finset.range (H - m * q), e ((β * ((m * q : ℕ) : ℝ)) * (k : ℝ))‖ ≤
        (H : ℝ) ^ 2 / (2 * (q : ℝ) * X) := by
      have hsub : M_lo ⊆ Finset.Icc 1 K := fun m hm => by
        simp only [M_lo, Finset.mem_filter, Finset.mem_Icc] at hm
        exact Finset.mem_Icc.mpr ⟨hm.1.1, hm.2⟩
      have hcard : (M_lo.card : ℝ) ≤ (K : ℝ) := by
        have := Finset.card_le_card hsub
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
        exact_mod_cast this
      calc ∑ m ∈ M_lo, ‖∑ k ∈ Finset.range (H - m * q), e ((β * ((m * q : ℕ) : ℝ)) * (k : ℝ))‖
          ≤ ∑ _m ∈ M_lo, (H : ℝ) := Finset.sum_le_sum fun m _ =>
              (geom_sum_e_le_card (H - m * q) _).trans (by exact_mod_cast Nat.sub_le H (m * q))
        _ = (M_lo.card : ℝ) * (H : ℝ) := by simp
        _ ≤ (K : ℝ) * (H : ℝ) := by gcongr
        _ ≤ (1 / (2 * |δ| * (q : ℝ) * (H : ℝ))) * (H : ℝ) := by gcongr
        _ = (H : ℝ) ^ 2 / (2 * (q : ℝ) * X) := by
            simp only [X]; field_simp [hδpos.ne', hqpos.ne', hHpos.ne']
    have hhi : ∑ m ∈ M_hi,
        ‖∑ k ∈ Finset.range (H - m * q), e ((β * ((m * q : ℕ) : ℝ)) * (k : ℝ))‖ ≤
        ((H : ℝ) ^ 2 / (2 * (q : ℝ) * X)) * (4 * Real.sqrt X - 1) := by
      by_cases hMK : M_max ≤ K
      · have hemp : M_hi = ∅ := by
          ext m; simp only [M_hi, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty,
            iff_false, not_and, not_not]
          intro hm; omega
        rw [hemp, Finset.sum_empty]
        have hsqrtX : 1 < Real.sqrt X := by rw [Real.lt_sqrt (by norm_num)]; linarith
        have : 0 ≤ 4 * Real.sqrt X - 1 := by linarith
        positivity
      · push Not at hMK
        have hhi_eq : M_hi = Finset.Icc (K + 1) M_max := by
          ext m; simp only [M_hi, Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hhi_eq]
        have hterm : ∀ m ∈ Finset.Icc (K + 1) M_max,
            ‖∑ k ∈ Finset.range (H - m * q), e ((β * ((m * q : ℕ) : ℝ)) * (k : ℝ))‖ ≤
            ((H : ℝ) ^ 2 / (2 * (q : ℝ) * X)) * ((1 : ℝ) / (m : ℝ)) := by
          intro m hm
          have hm_mem : m ∈ Finset.Icc 1 M_max := Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩
          have hmpos : (0 : ℝ) < (m : ℝ) := by
            have := (Finset.mem_Icc.mp hm_mem).1; exact_mod_cast this
          have hd := hdist_mul m hm_mem
          have hdpos : 0 < distZ (β * ((m * q : ℕ) : ℝ)) := by rw [hd]; positivity
          calc ‖∑ k ∈ Finset.range (H - m * q), e ((β * ((m * q : ℕ) : ℝ)) * (k : ℝ))‖
              ≤ 1 / (2 * distZ (β * ((m * q : ℕ) : ℝ))) := geom_sum_e_le_inv _ hdpos
            _ = 1 / (2 * (|δ| * (q : ℝ) * (m : ℝ))) := by rw [hd]
            _ = ((H : ℝ) ^ 2 / (2 * (q : ℝ) * X)) * ((1 : ℝ) / (m : ℝ)) := by
                simp only [X]; field_simp [hδpos.ne', hqpos.ne', hHpos.ne', hmpos.ne']
        have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
        have hMpos : (0 : ℝ) < (M_max : ℝ) := by exact_mod_cast (show 1 ≤ M_max by omega)
        have hM_le : (M_max : ℝ) ≤ (H : ℝ) / (q : ℝ) := by
          rw [le_div_iff₀ hqpos]
          have : M_max * q ≤ H := (Nat.div_mul_le_self (H - 1) q).trans (Nat.sub_le H 1)
          exact_mod_cast this
        have hratio : (M_max : ℝ) / (K : ℝ) ≤ 4 * X := by
          rw [div_le_iff₀ hKpos]
          calc (M_max : ℝ) ≤ (H : ℝ) / (q : ℝ) := hM_le
            _ = 4 * X * ((H : ℝ) / (4 * (q : ℝ) * X)) := by
                field_simp [hqpos.ne', (show X ≠ 0 by linarith)]
            _ ≤ 4 * X * (K : ℝ) := by gcongr
        have hlog_bound : Real.log (M_max : ℝ) - Real.log (K : ℝ) ≤ 4 * Real.sqrt X - 1 := by
          rw [← Real.log_div hMpos.ne' hKpos.ne']
          have h1 := Real.log_le_log (div_pos hMpos hKpos) hratio
          have h2 := log_le_two_sqrt_sub_two (show 0 < 4 * X by linarith)
          have h4X : Real.sqrt (4 * X) = 2 * Real.sqrt X := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
              show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith
        calc ∑ m ∈ Finset.Icc (K + 1) M_max,
                ‖∑ k ∈ Finset.range (H - m * q), e ((β * ((m * q : ℕ) : ℝ)) * (k : ℝ))‖
            ≤ ∑ m ∈ Finset.Icc (K + 1) M_max,
                ((H : ℝ) ^ 2 / (2 * (q : ℝ) * X)) * ((1 : ℝ) / (m : ℝ)) :=
              Finset.sum_le_sum hterm
          _ = ((H : ℝ) ^ 2 / (2 * (q : ℝ) * X)) *
                ∑ m ∈ Finset.Icc (K + 1) M_max, (1 : ℝ) / (m : ℝ) := (Finset.mul_sum _ _ _).symm
          _ ≤ ((H : ℝ) ^ 2 / (2 * (q : ℝ) * X)) * (Real.log (M_max : ℝ) - Real.log (K : ℝ)) := by
              gcongr; exact sum_inv_Icc_le_log (by omega) hMK.le
          _ ≤ ((H : ℝ) ^ 2 / (2 * (q : ℝ) * X)) * (4 * Real.sqrt X - 1) := by gcongr
    have hqge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hsqrtX_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
    calc (∑ m ∈ M_lo, _) + (∑ m ∈ M_hi, _)
        ≤ (H : ℝ) ^ 2 / (2 * (q : ℝ) * X) +
          ((H : ℝ) ^ 2 / (2 * (q : ℝ) * X)) * (4 * Real.sqrt X - 1) := add_le_add hlo hhi
      _ = 2 * (H : ℝ) ^ 2 / ((q : ℝ) * Real.sqrt X) := by
          have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (by linarith)
          field_simp [hqpos.ne', hsqrtX_pos.ne', (show X ≠ 0 by linarith)]
          nlinarith
      _ ≤ 2 * (H : ℝ) ^ 2 / Real.sqrt X := by
          apply div_le_div_of_nonneg_left (by positivity) hsqrtX_pos
          nlinarith
  rw [hdiv_reindex]
  linarith

/-- Two-phase Weyl major-arc theorem: if `‖∑_{h=1}^H e(θ h²)‖ ≥ η H` and `H ≥ (400 / η²)²`,
then `θ` lies within `32 / (η⁴ H²)` of a rational `a / q'` with `1 ≤ q' ≤ 8 / η²`. -/
lemma weyl_major_arc {θ η : ℝ} {H : ℕ}
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hH : (400 / η ^ 2) ^ 2 ≤ (H : ℝ))
    (hbig : η * (H : ℝ) ≤ ‖∑ h ∈ Finset.Icc 1 H, e (θ * ((h : ℝ) ^ 2))‖) :
    ∃ q' : ℕ, ∃ a : ℤ, 1 ≤ q' ∧ (q' : ℝ) ≤ 8 / η ^ 2 ∧
      |θ - (a : ℝ) / (q' : ℝ)| ≤ 32 / (η ^ 4 * (H : ℝ) ^ 2) := by
  have hsqrtH : 400 / η ^ 2 ≤ Real.sqrt (H : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hH
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hHge400 : (400 : ℝ) ≤ Real.sqrt (H : ℝ) := by
    have hη2 : η ^ 2 ≤ 1 := by nlinarith
    have : 400 ≤ 400 / η ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hH_ge_160000 : (160000 : ℝ) ≤ (H : ℝ) := by
    have h1 : (400 : ℝ) ^ 2 ≤ (Real.sqrt (H : ℝ)) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (Nat.cast_nonneg H)] at h1
    linarith
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ (H : ℝ) := by linarith
    exact_mod_cast this
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  set β : ℝ := 2 * θ
  obtain ⟨q, a, hq1, hq4H, hcop, happrox⟩ := dirichlet_approx β (Q := 4 * H) (by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  set δ : ℝ := β - (a : ℝ) / (q : ℝ)
  have hδ : |δ| ≤ 1 / (4 * (q : ℝ) * (H : ℝ)) := by
    calc |δ| ≤ 1 / ((q : ℝ) * ((4 * H : ℕ) : ℝ)) := happrox
      _ = 1 / (4 * (q : ℝ) * (H : ℝ)) := by push_cast; ring
  have hweyl : η ^ 2 * (H : ℝ) ^ 2 ≤
      (H : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 (H - 1),
        ‖∑ m ∈ Finset.range (H - d), e ((β * (d : ℝ)) * (m : ℝ))‖ := by
    have h1 : (η * (H : ℝ)) ^ 2 ≤ ‖∑ h ∈ Finset.Icc 1 H, e (θ * ((h : ℝ) ^ 2))‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbig 2
    have h2 : η ^ 2 * (H : ℝ) ^ 2 ≤ ‖∑ h ∈ Finset.Icc 1 H, e (θ * ((h : ℝ) ^ 2))‖ ^ 2 := by
      linarith
    simpa [β] using h2.trans (weyl_sq_bound θ H)
  -- Phase 1: q ≤ 4 / η²
  have hq_small : (q : ℝ) ≤ 4 / η ^ 2 := by
    have hsum1 := weyl_phase1_sum_bound hH1 hq1 hq4H hcop hδ
    have hsmall_err : (H : ℝ) + 80 * (H : ℝ) * Real.sqrt (H : ℝ) ≤ (1 / 2) * η ^ 2 * (H : ℝ) ^ 2 := by
      have h1 : (H : ℝ) ≤ (H : ℝ) * Real.sqrt (H : ℝ) := by
        nlinarith [Real.sqrt_nonneg (H : ℝ)]
      have hsq : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hHpos.le
      have h3 : (400 : ℝ) ≤ η ^ 2 * Real.sqrt (H : ℝ) := by
        rwa [div_le_iff₀ (by positivity), mul_comm] at hsqrtH
      nlinarith
    have h2div : 2 * ((H : ℝ) ^ 2 / (q : ℝ)) = 2 * (H : ℝ) ^ 2 / (q : ℝ) := by ring
    have hmain : (1 / 2) * η ^ 2 * (H : ℝ) ^ 2 ≤ 2 * (H : ℝ) ^ 2 / (q : ℝ) := by linarith
    rw [le_div_iff₀ (by positivity)]
    have hmul : (q : ℝ) * ((1 / 2) * η ^ 2 * (H : ℝ) ^ 2) ≤ 2 * (H : ℝ) ^ 2 := by
      rwa [le_div_iff₀ hqpos, mul_comm] at hmain
    have hH2pos : (0 : ℝ) < (H : ℝ) ^ 2 := by positivity
    nlinarith
  -- Phase 2: |δ| ≤ 64 / (η⁴ H²)
  have hδ_small : |δ| ≤ 64 / (η ^ 4 * (H : ℝ) ^ 2) := by
    set X : ℝ := |δ| * (H : ℝ) ^ 2
    by_cases hX1 : X ≤ 1
    · rw [le_div_iff₀ (by positivity)]
      have hη4 : η ^ 4 ≤ 1 := by
        have : η ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have : X * η ^ 4 ≤ 1 := by nlinarith [show 0 ≤ X by positivity]
      calc |δ| * (η ^ 4 * (H : ℝ) ^ 2) = X * η ^ 4 := by simp [X]; ring
        _ ≤ 1 := this
        _ ≤ 64 := by norm_num
    · push Not at hX1
      have hsum2 := weyl_phase2_sum_bound hH1 hq1 hcop hδ hX1
      have herr2 : (H : ℝ) + 2 * ((H : ℝ) * (q : ℝ)) ≤ (1 / 2) * η ^ 2 * (H : ℝ) ^ 2 := by
        have h1 : 2 * ((H : ℝ) * (q : ℝ)) ≤ 8 * (H : ℝ) / η ^ 2 := by
          calc 2 * ((H : ℝ) * (q : ℝ)) ≤ 2 * ((H : ℝ) * (4 / η ^ 2)) := by gcongr
            _ = 8 * (H : ℝ) / η ^ 2 := by ring
        have h2 : (H : ℝ) ≤ (H : ℝ) / η ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          have : η ^ 2 ≤ 1 := by nlinarith
          nlinarith
        have h3 : 9 * (H : ℝ) / η ^ 2 ≤ (1 / 2) * η ^ 2 * (H : ℝ) ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          have hH_big : (160000 : ℝ) / η ^ 4 ≤ (H : ℝ) := by
            have : (400 / η ^ 2) ^ 2 = 160000 / η ^ 4 := by ring
            linarith
          have hH_mul : (160000 : ℝ) ≤ (H : ℝ) * η ^ 4 := by
            rwa [div_le_iff₀ (by positivity)] at hH_big
          nlinarith
        have hsum9 : 8 * (H : ℝ) / η ^ 2 + (H : ℝ) / η ^ 2 = 9 * (H : ℝ) / η ^ 2 := by ring
        linarith
      have hsum2' : ∑ d ∈ Finset.Icc 1 (H - 1),
          ‖∑ m ∈ Finset.range (H - d), e ((β * (d : ℝ)) * (m : ℝ))‖ ≤
          (H : ℝ) * (q : ℝ) + 2 * (H : ℝ) ^ 2 / Real.sqrt X := hsum2
      have h4div : 2 * (2 * (H : ℝ) ^ 2 / Real.sqrt X) = 4 * (H : ℝ) ^ 2 / Real.sqrt X := by ring
      have hmain2 : (1 / 2) * η ^ 2 * (H : ℝ) ^ 2 ≤ 4 * (H : ℝ) ^ 2 / Real.sqrt X := by linarith
      have hsqrtX_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
      have hsqrtX_le : Real.sqrt X ≤ 8 / η ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hmul : Real.sqrt X * ((1 / 2) * η ^ 2 * (H : ℝ) ^ 2) ≤ 4 * (H : ℝ) ^ 2 := by
          rwa [le_div_iff₀ hsqrtX_pos, mul_comm] at hmain2
        have hH2pos : (0 : ℝ) < (H : ℝ) ^ 2 := by positivity
        nlinarith
      have hX_le : X ≤ 64 / η ^ 4 := by
        have hsq : (Real.sqrt X) ^ 2 ≤ (8 / η ^ 2) ^ 2 := by nlinarith
        rw [Real.sq_sqrt (by linarith)] at hsq
        have : (8 / η ^ 2) ^ 2 = 64 / η ^ 4 := by ring
        linarith
      rw [le_div_iff₀ (by positivity)]
      have hX_mul : X * η ^ 4 ≤ 64 := by rwa [le_div_iff₀ (by positivity)] at hX_le
      calc |δ| * (η ^ 4 * (H : ℝ) ^ 2) = X * η ^ 4 := by simp [X]; ring
        _ ≤ 64 := hX_mul
  refine ⟨2 * q, a, by omega, ?_, ?_⟩
  · have h8 : 2 * (4 / η ^ 2) = 8 / η ^ 2 := by ring
    push_cast; linarith
  · have hhalf : θ - (a : ℝ) / ((2 * q : ℕ) : ℝ) = δ / 2 := by
      simp only [δ, β]; push_cast; field_simp [hqpos.ne']
    rw [hhalf, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |δ| / 2 ≤ (64 / (η ^ 4 * (H : ℝ) ^ 2)) / 2 := by linarith
      _ = 32 / (η ^ 4 * (H : ℝ) ^ 2) := by ring

/- Section 5: Counting major-arc frequencies, density increment, and iteration -/

lemma card_near_center_le (S : Finset ℕ) (c : ℝ) (R : ℕ)
    (hS : ∀ r ∈ S, |(r : ℝ) - c| ≤ (R : ℝ)) : S.card ≤ 2 * R + 1 := by
  by_cases hne : S.Nonempty
  · let m := S.min' hne
    have hm : m ∈ S := Finset.min'_mem S hne
    have hsub : S ⊆ Finset.Icc m (m + 2 * R) := by
      intro r hr
      rw [Finset.mem_Icc]
      refine ⟨Finset.min'_le S r hr, ?_⟩
      have h1 := hS r hr
      have h2 := hS m hm
      have hdiff : (r : ℝ) - (m : ℝ) ≤ 2 * (R : ℝ) := by
        have htri := abs_sub_le (r : ℝ) c (m : ℝ)
        have hle := le_abs_self ((r : ℝ) - (m : ℝ))
        rw [abs_sub_comm c (m : ℝ)] at htri
        linarith
      have hR : (r : ℝ) ≤ ((m + 2 * R : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast hR
    calc S.card ≤ (Finset.Icc m (m + 2 * R)).card := Finset.card_le_card hsub
      _ = 2 * R + 1 := by simp [Nat.card_Icc]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

lemma sum_range_prog_decomp {α : Type*} [AddCommMonoid α] (T s M' : ℕ) (F : ℕ → α) :
    ∑ x ∈ Finset.range (T * (s * M')), F x =
      ∑ t ∈ Finset.range T, ∑ u ∈ Finset.range s, ∑ m ∈ Finset.range M',
        F (t * (s * M') + u + s * m) := by
  by_cases hs : s = 0
  · subst hs; simp
  by_cases hM : M' = 0
  · subst hM; simp
  have hspos : 0 < s := Nat.pos_of_ne_zero hs
  have hMpos : 0 < M' := Nat.pos_of_ne_zero hM
  have hWpos : 0 < s * M' := Nat.mul_pos hspos hMpos
  rw [← Finset.sum_product', ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1.1 * (s * M') + p.1.2 + s * p.2) ?_ ?_ ?_ ?_
  · intro ⟨⟨t, u⟩, m⟩ hp
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    have h1 : u + s * m < s * M' := by
      have : s * (m + 1) ≤ s * M' := Nat.mul_le_mul_left s (Nat.succ_le_of_lt hp.2)
      nlinarith
    have h2 : (t + 1) * (s * M') ≤ T * (s * M') :=
      Nat.mul_le_mul_right (s * M') (Nat.succ_le_of_lt hp.1.1)
    nlinarith
  · intro ⟨⟨t₁, u₁⟩, m₁⟩ hp₁ ⟨⟨t₂, u₂⟩, m₂⟩ hp₂ heq
    dsimp only at heq
    simp only [Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    have hr₁ : u₁ + s * m₁ < s * M' := by
      have := Nat.mul_le_mul_left s (Nat.succ_le_of_lt hp₁.2); nlinarith
    have hr₂ : u₂ + s * m₂ < s * M' := by
      have := Nat.mul_le_mul_left s (Nat.succ_le_of_lt hp₂.2); nlinarith
    have hdiv1 : ((s * M') * t₁ + (u₁ + s * m₁)) / (s * M') = t₁ := by
      rw [Nat.mul_add_div hWpos, Nat.div_eq_of_lt hr₁, add_zero]
    have hdiv2 : ((s * M') * t₂ + (u₂ + s * m₂)) / (s * M') = t₂ := by
      rw [Nat.mul_add_div hWpos, Nat.div_eq_of_lt hr₂, add_zero]
    have ht : t₁ = t₂ := by
      have h1 : (s * M') * t₁ + (u₁ + s * m₁) = (s * M') * t₂ + (u₂ + s * m₂) := by linarith
      rw [← hdiv1, ← hdiv2, h1]
    have hrem : s * m₁ + u₁ = s * m₂ + u₂ := by
      subst ht; linarith
    have hm1 : (s * m₁ + u₁) / s = m₁ := by
      rw [Nat.mul_add_div hspos, Nat.div_eq_of_lt hp₁.1.2, add_zero]
    have hm2 : (s * m₂ + u₂) / s = m₂ := by
      rw [Nat.mul_add_div hspos, Nat.div_eq_of_lt hp₂.1.2, add_zero]
    have hm : m₁ = m₂ := by rw [← hm1, ← hm2, hrem]
    have hu : u₁ = u₂ := by subst hm; linarith
    subst ht hu hm; rfl
  · intro x hx
    rw [Finset.mem_range] at hx
    let W := s * M'
    let t := x / W
    let r := x % W
    let m := r / s
    let u := r % s
    refine ⟨⟨⟨t, u⟩, m⟩, ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      refine ⟨⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt r hspos⟩, ?_⟩
      exact Nat.div_lt_of_lt_mul (Nat.mod_lt x hWpos)
    · have h1 : W * t + r = x := Nat.div_add_mod x W
      have h2 : s * m + u = r := Nat.div_add_mod r s
      change t * W + u + s * m = x
      linarith
  · intro _ _; rfl

/-- Step A of density increment: Fourier energy of `f = 1_A - α_act 1_{[0,N)}` concentrates
on the set `B` of frequencies with large quadratic exponential sum. -/
lemma dft_large_freq_sum {N H : ℕ} {A : Finset ℕ} {α₀ : ℝ}
    (hα₀ : 0 < α₀) (hN1 : 1 ≤ N) (hH1 : 1 ≤ H)
    (hA : A ⊆ Finset.range N)
    (hα_ge : α₀ * (N : ℝ) ≤ (A.card : ℝ))
    (hHsq_le : ((H ^ 2 : ℕ) : ℝ) ≤ α₀ * (N : ℝ) / 4)
    (hHsq_lt_N : H ^ 2 < N)
    (hfree : ∀ x ∈ A, ∀ h : ℕ, 1 ≤ h → x + h ^ 2 ∉ A) :
    let P := 2 * N + 1
    let α_act : ℝ := (A.card : ℝ) / (N : ℝ)
    let f : ℕ → ℂ := fun x =>
      ((if x < N then (if x ∈ A then (1 : ℝ) else 0) - α_act else 0 : ℝ) : ℂ)
    let B := ((Finset.range P).erase 0).filter
      (fun r : ℕ => (α₀ ^ 2 / 4) * (H : ℝ) ≤
        ‖∑ h ∈ Finset.Icc 1 H, e (((r : ℝ) / (P : ℝ)) * ((h : ℝ) ^ 2))‖)
    α₀ * (N : ℝ) ≤ ∑ r ∈ B, ‖dft P f r‖ := by
  classical
  intro P α_act f B
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hPpos : 0 < P := by omega
  have hHR_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hα₀_le_act : α₀ ≤ α_act := by rw [le_div_iff₀ hNpos]; exact hα_ge
  have hact_le_1 : α_act ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast (show A.card ≤ N by simpa using Finset.card_le_card hA)
  let A' : Finset ℕ := A.filter (fun x => x < N - H ^ 2)
  have hA'_sub_A : A' ⊆ A := Finset.filter_subset _ _
  have hA'_sub_N : A' ⊆ Finset.range N := hA'_sub_A.trans hA
  have hA'_card_ge : (3 / 4) * α_act * (N : ℝ) ≤ (A'.card : ℝ) := by
    have hdiff : A \ A' ⊆ Finset.Ico (N - H ^ 2) N := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rw [Finset.mem_Ico]
      have hxN : x < N := Finset.mem_range.mp (hA hx.1)
      have hxnot : ¬ (x < N - H ^ 2) := fun h => hx.2 (Finset.mem_filter.mpr ⟨hx.1, h⟩)
      omega
    have hdiff_card : (A \ A').card ≤ H ^ 2 := by
      calc (A \ A').card ≤ (Finset.Ico (N - H ^ 2) N).card := Finset.card_le_card hdiff
        _ = N - (N - H ^ 2) := Nat.card_Ico _ _
        _ = H ^ 2 := by omega
    have hsum_card : A'.card + (A \ A').card = A.card := by
      rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hA'_sub_A
    have hAcard_eq : (A.card : ℝ) = α_act * (N : ℝ) := (div_mul_cancel₀ _ hNpos.ne').symm
    have h1 : (A.card : ℝ) ≤ (A'.card : ℝ) + ((H ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast (show A.card ≤ A'.card + H ^ 2 by omega)
    nlinarith
  have hA'_pos : (0 : ℝ) < (A'.card : ℝ) := by
    have hact_pos : 0 < α_act := lt_of_lt_of_le hα₀ hα₀_le_act
    have : 0 < (3 / 4) * α_act * (N : ℝ) := by positivity
    linarith
  let g : ℕ → ℂ := fun x => if x ∈ A' then 1 else 0
  let Qset : Finset ℕ := (Finset.Icc 1 H).image (fun h => h ^ 2)
  let h_ind : ℕ → ℂ := fun s => if s ∈ Qset then 1 else 0
  have hdft_f_0 : dft P f 0 = 0 := by
    unfold dft
    simp only [Nat.cast_zero, zero_mul, zero_div, e_zero, mul_one]
    have hsub : ∑ x ∈ Finset.range P, f x = ∑ x ∈ Finset.range N, f x := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro x _ hxN
      have : ¬ x < N := by simpa [Finset.mem_range] using hxN
      simp [f, this]
    rw [hsub]
    have hR : ∑ x ∈ Finset.range N,
        (if x < N then (if x ∈ A then (1 : ℝ) else 0) - α_act else 0) = 0 := by
      have h1 : ∑ x ∈ Finset.range N,
          (if x < N then (if x ∈ A then (1 : ℝ) else 0) - α_act else 0) =
          (∑ x ∈ Finset.range N, if x ∈ A then (1 : ℝ) else 0) - ∑ _x ∈ Finset.range N, α_act := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x hx => by simp [Finset.mem_range.mp hx]
      rw [h1]
      have h2 : (∑ x ∈ Finset.range N, if x ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA]; simp
      rw [h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp only [α_act]; field_simp [hNpos.ne']; ring
    simp only [f]
    rw [← Complex.ofReal_sum, hR, Complex.ofReal_zero]
  have hdft_h_eq : ∀ r : ℕ, dft P h_ind r =
      ∑ h ∈ Finset.Icc 1 H, e (((r : ℝ) / (P : ℝ)) * ((h : ℝ) ^ 2)) := by
    intro r
    unfold dft
    have hQsub : Qset ⊆ Finset.range P := by
      intro s hs
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
      rw [Finset.mem_range]
      have : h ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left (Finset.mem_Icc.mp hh).2 2
      omega
    have h1 : ∑ s ∈ Finset.range P, h_ind s * e ((r : ℝ) * (s : ℝ) / (P : ℝ)) =
        ∑ s ∈ Qset, e ((r : ℝ) * (s : ℝ) / (P : ℝ)) := by
      rw [← Finset.sum_subset hQsub]
      · refine Finset.sum_congr rfl fun s hs => by simp [h_ind, hs]
      · intro s _ hs; simp [h_ind, hs]
    rw [h1, Finset.sum_image]
    · refine Finset.sum_congr rfl fun h _ => by congr 1; push_cast; ring
    · intro h₁ _ h₂ _ heq; exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) heq
  have hg_supp : ∀ x, N ≤ x → g x = 0 := fun x hx => by
    have : x ∉ A' := fun h => by have := Finset.mem_range.mp (hA'_sub_N h); omega
    simp [g, this]
  have hh_supp : ∀ s, N ≤ s → h_ind s = 0 := fun s hs => by
    have : s ∉ Qset := fun hmem => by
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hmem
      have : h ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left (Finset.mem_Icc.mp hh).2 2
      omega
    simp [h_ind, this]
  have hcorr := dft_triple_corr hPpos (by omega : 2 * N ≤ P) f g h_ind hg_supp hh_supp
  have hrhs_eval :
      (∑ x ∈ Finset.range N, ∑ s ∈ Finset.range N,
          f (x + s) * starRingEnd ℂ (g x) * starRingEnd ℂ (h_ind s)) =
        -(((α_act * (A'.card : ℝ) * (H : ℝ) : ℝ) : ℂ)) := by
    have hQsubN : Qset ⊆ Finset.range N := fun s hs => by
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
      rw [Finset.mem_range]
      have : h ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left (Finset.mem_Icc.mp hh).2 2
      omega
    have hx_red : ∀ x ∈ Finset.range N,
        (∑ s ∈ Finset.range N, f (x + s) * starRingEnd ℂ (g x) * starRingEnd ℂ (h_ind s)) =
        if x ∈ A' then ∑ s ∈ Qset, f (x + s) else 0 := by
      intro x _
      by_cases hx : x ∈ A'
      · rw [if_pos hx]
        have hsub : ∑ s ∈ Qset, f (x + s) * starRingEnd ℂ (g x) * starRingEnd ℂ (h_ind s) =
            ∑ s ∈ Finset.range N, f (x + s) * starRingEnd ℂ (g x) * starRingEnd ℂ (h_ind s) := by
          apply Finset.sum_subset hQsubN
          intro s _ hs; simp [h_ind, hs]
        rw [← hsub]
        exact Finset.sum_congr rfl fun s hs => by simp [g, h_ind, hx, hs]
      · rw [if_neg hx]
        exact Finset.sum_eq_zero fun s _ => by simp [g, hx]
    rw [Finset.sum_congr rfl hx_red, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA'_sub_N]
    have hQcard : Qset.card = H := by
      rw [Finset.card_image_of_injOn]
      · simp [Nat.card_Icc]
      · intro h₁ _ h₂ _ heq; exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) heq
    calc ∑ x ∈ A', ∑ s ∈ Qset, f (x + s)
        = ∑ x ∈ A', ∑ _s ∈ Qset, -((α_act : ℂ)) := by
          refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun s hs => ?_
          obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
          have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
          have hxlt : x < N - H ^ 2 := (Finset.mem_filter.mp hx).2
          have hsq : h ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left (Finset.mem_Icc.mp hh).2 2
          have hltN : x + h ^ 2 < N := by omega
          have hnotA : x + h ^ 2 ∉ A := hfree x (hA'_sub_A hx) h hh1
          simp [f, hltN, hnotA]
      _ = -(((α_act * (A'.card : ℝ) * (H : ℝ) : ℝ) : ℂ)) := by
          simp [Finset.sum_const, hQcard]; ring
  rw [hrhs_eval] at hcorr
  have hmain_lb : (P : ℝ) * α_act * (A'.card : ℝ) * (H : ℝ) ≤
      ∑ r ∈ (Finset.range P).erase 0, ‖dft P f r‖ * ‖dft P g r‖ * ‖dft P h_ind r‖ := by
    have hnorm_rhs : ‖(P : ℂ) * -(((α_act * (A'.card : ℝ) * (H : ℝ) : ℝ) : ℂ))‖ =
        (P : ℝ) * α_act * (A'.card : ℝ) * (H : ℝ) := by
      rw [norm_mul, Complex.norm_natCast, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      ring
    rw [← hnorm_rhs, ← hcorr]
    have h0mem : (0 : ℕ) ∈ Finset.range P := Finset.mem_range.mpr hPpos
    rw [← Finset.add_sum_erase _ _ h0mem, hdft_f_0, zero_mul, zero_mul, zero_add]
    calc ‖∑ r ∈ (Finset.range P).erase 0,
            dft P f r * starRingEnd ℂ (dft P g r) * starRingEnd ℂ (dft P h_ind r)‖
        ≤ ∑ r ∈ (Finset.range P).erase 0,
            ‖dft P f r * starRingEnd ℂ (dft P g r) * starRingEnd ℂ (dft P h_ind r)‖ :=
          norm_sum_le _ _
      _ = ∑ r ∈ (Finset.range P).erase 0, ‖dft P f r‖ * ‖dft P g r‖ * ‖dft P h_ind r‖ :=
          Finset.sum_congr rfl fun r _ => by simp
  -- Split into B and B_compl
  have hB_eq : B = ((Finset.range P).erase 0).filter
      (fun r => (α₀ ^ 2 / 4) * (H : ℝ) ≤ ‖dft P h_ind r‖) := by
    ext r; simp only [B, Finset.mem_filter, hdft_h_eq]
  let B_compl := ((Finset.range P).erase 0).filter
    (fun r => ¬ (α₀ ^ 2 / 4) * (H : ℝ) ≤ ‖dft P h_ind r‖)
  have hsplit_B :
      ∑ r ∈ (Finset.range P).erase 0, ‖dft P f r‖ * ‖dft P g r‖ * ‖dft P h_ind r‖ =
      (∑ r ∈ B, ‖dft P f r‖ * ‖dft P g r‖ * ‖dft P h_ind r‖) +
      (∑ r ∈ B_compl, ‖dft P f r‖ * ‖dft P g r‖ * ‖dft P h_ind r‖) := by
    rw [hB_eq]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- Cauchy-Schwarz + Parseval on B_compl
  have hf_l2 : ∑ x ∈ Finset.range P, ‖f x‖ ^ 2 ≤ (N : ℝ) := by
    have hsub : ∑ x ∈ Finset.range P, ‖f x‖ ^ 2 = ∑ x ∈ Finset.range N, ‖f x‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro x _ hxN
      have : ¬ x < N := by simpa [Finset.mem_range] using hxN
      simp [f, this]
    rw [hsub]
    calc ∑ x ∈ Finset.range N, ‖f x‖ ^ 2
        ≤ ∑ _x ∈ Finset.range N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxN : x < N := Finset.mem_range.mp hx
          simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs, if_pos hxN]
          by_cases hxA : x ∈ A
          · rw [if_pos hxA]; nlinarith
          · rw [if_neg hxA]; nlinarith
      _ = (N : ℝ) := by simp
  have hg_l2 : ∑ x ∈ Finset.range P, ‖g x‖ ^ 2 ≤ (N : ℝ) := by
    have hsub : ∑ x ∈ Finset.range P, ‖g x‖ ^ 2 = ∑ x ∈ Finset.range N, ‖g x‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro x _ hxN
      simp [hg_supp x (by simpa [Finset.mem_range] using hxN)]
    rw [hsub]
    calc ∑ x ∈ Finset.range N, ‖g x‖ ^ 2
        ≤ ∑ _x ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          by_cases hx : x ∈ A' <;> simp [g, hx]
      _ = (N : ℝ) := by simp
  have hCS : ∑ r ∈ Finset.range P, ‖dft P f r‖ * ‖dft P g r‖ ≤ (P : ℝ) * (N : ℝ) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range P)
      (fun r => ‖dft P f r‖) (fun r => ‖dft P g r‖)
    have hpf : ∑ r ∈ Finset.range P, ‖dft P f r‖ ^ 2 ≤ (P : ℝ) * (N : ℝ) := by
      rw [dft_parseval hPpos]; gcongr
    have hpg : ∑ r ∈ Finset.range P, ‖dft P g r‖ ^ 2 ≤ (P : ℝ) * (N : ℝ) := by
      rw [dft_parseval hPpos]; gcongr
    have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.range P, ‖dft P f r‖ * ‖dft P g r‖ :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hsq2 : (∑ r ∈ Finset.range P, ‖dft P f r‖ * ‖dft P g r‖) ^ 2 ≤ ((P : ℝ) * (N : ℝ)) ^ 2 := by
      calc (∑ r ∈ Finset.range P, ‖dft P f r‖ * ‖dft P g r‖) ^ 2
          ≤ (∑ r ∈ Finset.range P, ‖dft P f r‖ ^ 2) * (∑ r ∈ Finset.range P, ‖dft P g r‖ ^ 2) := hsq
        _ ≤ ((P : ℝ) * (N : ℝ)) * ((P : ℝ) * (N : ℝ)) :=
            mul_le_mul hpf hpg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = ((P : ℝ) * (N : ℝ)) ^ 2 := by ring
    have hPN_nonneg : 0 ≤ (P : ℝ) * (N : ℝ) := by positivity
    nlinarith
  have hcompl_ub :
      ∑ r ∈ B_compl, ‖dft P f r‖ * ‖dft P g r‖ * ‖dft P h_ind r‖ ≤
        (1 / 2) * (P : ℝ) * α_act * (A'.card : ℝ) * (H : ℝ) := by
    have h1 : ∑ r ∈ B_compl, ‖dft P f r‖ * ‖dft P g r‖ * ‖dft P h_ind r‖ ≤
        ((α₀ ^ 2 / 4) * (H : ℝ)) * ∑ r ∈ Finset.range P, ‖dft P f r‖ * ‖dft P g r‖ := by
      calc ∑ r ∈ B_compl, ‖dft P f r‖ * ‖dft P g r‖ * ‖dft P h_ind r‖
          ≤ ∑ r ∈ B_compl, ((α₀ ^ 2 / 4) * (H : ℝ)) * (‖dft P f r‖ * ‖dft P g r‖) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hlt : ‖dft P h_ind r‖ < (α₀ ^ 2 / 4) * (H : ℝ) :=
              not_le.mp (Finset.mem_filter.mp hr).2
            have hfg : 0 ≤ ‖dft P f r‖ * ‖dft P g r‖ :=
              mul_nonneg (norm_nonneg _) (norm_nonneg _)
            nlinarith
        _ = ((α₀ ^ 2 / 4) * (H : ℝ)) * ∑ r ∈ B_compl, ‖dft P f r‖ * ‖dft P g r‖ :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((α₀ ^ 2 / 4) * (H : ℝ)) * ∑ r ∈ Finset.range P, ‖dft P f r‖ * ‖dft P g r‖ := by
            gcongr
            exact (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have h2 : (α₀ ^ 2 / 4) * (N : ℝ) ≤ (1 / 2) * α_act * (A'.card : ℝ) := by
      have hαsq : α₀ ^ 2 ≤ α_act ^ 2 := by nlinarith
      nlinarith
    calc ∑ r ∈ B_compl, ‖dft P f r‖ * ‖dft P g r‖ * ‖dft P h_ind r‖
        ≤ ((α₀ ^ 2 / 4) * (H : ℝ)) * ((P : ℝ) * (N : ℝ)) := h1.trans (by gcongr)
      _ = (P : ℝ) * (H : ℝ) * ((α₀ ^ 2 / 4) * (N : ℝ)) := by ring
      _ ≤ (P : ℝ) * (H : ℝ) * ((1 / 2) * α_act * (A'.card : ℝ)) := by gcongr
      _ = (1 / 2) * (P : ℝ) * α_act * (A'.card : ℝ) * (H : ℝ) := by ring
  have hB_lb : (1 / 2) * (P : ℝ) * α_act * (A'.card : ℝ) * (H : ℝ) ≤
      ∑ r ∈ B, ‖dft P f r‖ * ‖dft P g r‖ * ‖dft P h_ind r‖ := by
    rw [hsplit_B] at hmain_lb; linarith
  have hB_ub : ∑ r ∈ B, ‖dft P f r‖ * ‖dft P g r‖ * ‖dft P h_ind r‖ ≤
      (∑ r ∈ B, ‖dft P f r‖) * ((A'.card : ℝ) * (H : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ => ?_
    have hg_ub : ‖dft P g r‖ ≤ (A'.card : ℝ) := by
      unfold dft
      have hA'P : A' ⊆ Finset.range P := hA'_sub_N.trans (Finset.range_mono (by omega))
      have hsub : ∑ x ∈ Finset.range P, g x * e ((r : ℝ) * (x : ℝ) / (P : ℝ)) =
          ∑ x ∈ A', e ((r : ℝ) * (x : ℝ) / (P : ℝ)) := by
        rw [← Finset.sum_subset hA'P]
        · refine Finset.sum_congr rfl fun x hx => by simp [g, hx]
        · intro x _ hx; simp [g, hx]
      rw [hsub]
      calc ‖∑ x ∈ A', e ((r : ℝ) * (x : ℝ) / (P : ℝ))‖
          ≤ ∑ x ∈ A', ‖e ((r : ℝ) * (x : ℝ) / (P : ℝ))‖ := norm_sum_le _ _
        _ = (A'.card : ℝ) := by simp [norm_e]
    have hh_ub : ‖dft P h_ind r‖ ≤ (H : ℝ) := by
      rw [hdft_h_eq]
      calc ‖∑ h ∈ Finset.Icc 1 H, e (((r : ℝ) / (P : ℝ)) * ((h : ℝ) ^ 2))‖
          ≤ ∑ h ∈ Finset.Icc 1 H, ‖e (((r : ℝ) / (P : ℝ)) * ((h : ℝ) ^ 2))‖ := norm_sum_le _ _
        _ = (H : ℝ) := by simp [norm_e, Nat.card_Icc]
    calc ‖dft P f r‖ * ‖dft P g r‖ * ‖dft P h_ind r‖
        ≤ ‖dft P f r‖ * (A'.card : ℝ) * (H : ℝ) := by
          have h1 : ‖dft P f r‖ * ‖dft P g r‖ ≤ ‖dft P f r‖ * (A'.card : ℝ) := by gcongr
          exact mul_le_mul h1 hh_ub (norm_nonneg _) (by positivity)
      _ = ‖dft P f r‖ * ((A'.card : ℝ) * (H : ℝ)) := by ring
  have h1 : (1 / 2) * (P : ℝ) * α_act ≤ ∑ r ∈ B, ‖dft P f r‖ := by
    have : ((1 / 2) * (P : ℝ) * α_act) * ((A'.card : ℝ) * (H : ℝ)) ≤
        (∑ r ∈ B, ‖dft P f r‖) * ((A'.card : ℝ) * (H : ℝ)) := by linarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hP2N : 2 * (N : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 2 * N ≤ P by omega)
  nlinarith

/-- Step B of density increment: extract a single major-arc frequency `r₀` with large `‖f̂(r₀)‖`. -/
lemma major_arc_large_freq {N H : ℕ} {α₀ : ℝ} {f : ℕ → ℂ}
    (hα₀ : 0 < α₀) (hα₁ : α₀ ≤ 1) (hN1 : 1 ≤ N)
    (hH_weyl : (400 / (α₀ ^ 2 / 4) ^ 2) ^ 2 ≤ (H : ℝ))
    (hHsq_ge : α₀ * (N : ℝ) / 16 ≤ (H : ℝ) ^ 2)
    (hB_sum : α₀ * (N : ℝ) ≤
      ∑ r ∈ ((Finset.range (2 * N + 1)).erase 0).filter
        (fun r : ℕ => (α₀ ^ 2 / 4) * (H : ℝ) ≤
          ‖∑ h ∈ Finset.Icc 1 H, e (((r : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) * ((h : ℝ) ^ 2))‖),
        ‖dft (2 * N + 1) f r‖) :
    let η : ℝ := α₀ ^ 2 / 4
    let Q_bound : ℕ := Nat.floor (8 / η ^ 2)
    let D_approx : ℝ := 1536 / (α₀ * η ^ 4)
    let R_rad : ℕ := Nat.ceil D_approx
    let C_B : ℕ := Q_bound * (3 * Q_bound + 1) * (2 * R_rad + 1)
    ∃ r₀ q' : ℕ, ∃ a : ℤ,
      1 ≤ q' ∧ q' ≤ Q_bound ∧
      (α₀ / (C_B : ℝ)) * (N : ℝ) ≤ ‖dft (2 * N + 1) f r₀‖ ∧
      |(r₀ : ℝ) / ((2 * N + 1 : ℕ) : ℝ) - (a : ℝ) / (q' : ℝ)| ≤ D_approx / (N : ℝ) := by
  classical
  intro η Q_bound D_approx R_rad C_B
  let P : ℕ := 2 * N + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hPR_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    have : α₀ ^ 2 ≤ 1 := by nlinarith
    simp only [η]; linarith
  have hQ_pos : 1 ≤ Q_bound := by
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ (by positivity)]
    have : η ^ 2 ≤ 1 := by nlinarith
    linarith
  have hCB_pos : 1 ≤ C_B := Nat.mul_pos (Nat.mul_pos hQ_pos (by omega)) (by omega)
  have hHpos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (by positivity) hH_weyl
  have hP_div_Hsq : (P : ℝ) / (H : ℝ) ^ 2 ≤ 48 / α₀ := by
    have hP3N : (P : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast (show P ≤ 3 * N by omega)
    rw [div_le_div_iff₀ (by positivity) hα₀]
    nlinarith
  let B := ((Finset.range P).erase 0).filter
    (fun r : ℕ => η * (H : ℝ) ≤ ‖∑ h ∈ Finset.Icc 1 H, e (((r : ℝ) / (P : ℝ)) * ((h : ℝ) ^ 2))‖)
  have hB_weyl : ∀ r ∈ B,
      ∃ q' : ℕ, ∃ a : ℤ, 1 ≤ q' ∧ q' ≤ Q_bound ∧
        -(Q_bound : ℤ) ≤ a ∧ a ≤ 2 * (Q_bound : ℤ) ∧
        |(r : ℝ) / (P : ℝ) - (a : ℝ) / (q' : ℝ)| ≤ D_approx / (N : ℝ) ∧
        |(r : ℝ) - (P : ℝ) * ((a : ℝ) / (q' : ℝ))| ≤ (R_rad : ℝ) := by
    intro r hr
    have hrB := Finset.mem_filter.mp hr
    have hrP : r < P := Finset.mem_range.mp (Finset.mem_of_mem_erase hrB.1)
    obtain ⟨q', a, hq'1, hq'le, hdist⟩ := weyl_major_arc hη0 hη1 hH_weyl hrB.2
    have hq'Q : q' ≤ Q_bound := Nat.le_floor hq'le
    have hdist_lt1 : 32 / (η ^ 4 * (H : ℝ) ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have h1 : (400 : ℝ) ^ 2 ≤ η ^ 4 * (H : ℝ) := by
        have : (400 / η ^ 2) ^ 2 = 400 ^ 2 / η ^ 4 := by ring
        rw [this, div_le_iff₀ (by positivity), mul_comm] at hH_weyl
        exact hH_weyl
      have hHge1 : (1 : ℝ) ≤ (H : ℝ) := by
        have h2 : η ^ 2 ≤ 1 := by nlinarith
        have hsq0 : 0 ≤ η ^ 2 := sq_nonneg η
        have hη4 : η ^ 4 ≤ 1 := by nlinarith
        nlinarith
      nlinarith
    have hr_div_lt1 : (r : ℝ) / (P : ℝ) < 1 := by rw [div_lt_one hPR_pos]; exact_mod_cast hrP
    have hr_div_ge0 : 0 ≤ (r : ℝ) / (P : ℝ) := by positivity
    have hq'posR : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
    have ha_lo : -(Q_bound : ℤ) ≤ a := by
      have ha_div_lo : -1 < (a : ℝ) / (q' : ℝ) := by have := (abs_le.mp hdist).2; linarith
      have h1 : -(q' : ℝ) < (a : ℝ) := by have := (lt_div_iff₀ hq'posR).mp ha_div_lo; linarith
      have hq'leR : (q' : ℝ) ≤ (Q_bound : ℝ) := by exact_mod_cast hq'Q
      have h2 : -(Q_bound : ℝ) < (a : ℝ) := by linarith
      have h3 : -(Q_bound : ℤ) < a := by exact_mod_cast h2
      omega
    have ha_hi : a ≤ 2 * (Q_bound : ℤ) := by
      have ha_div_hi : (a : ℝ) / (q' : ℝ) < 2 := by have := (abs_le.mp hdist).1; linarith
      have h1 : (a : ℝ) < 2 * (q' : ℝ) := by have := (div_lt_iff₀ hq'posR).mp ha_div_hi; linarith
      have hq'leR : (q' : ℝ) ≤ (Q_bound : ℝ) := by exact_mod_cast hq'Q
      have h2 : (a : ℝ) < 2 * (Q_bound : ℝ) := by linarith
      have h3 : a < 2 * (Q_bound : ℤ) := by exact_mod_cast h2
      omega
    have hdist_N : |(r : ℝ) / (P : ℝ) - (a : ℝ) / (q' : ℝ)| ≤ D_approx / (N : ℝ) := by
      calc |(r : ℝ) / (P : ℝ) - (a : ℝ) / (q' : ℝ)|
          ≤ 32 / (η ^ 4 * (H : ℝ) ^ 2) := hdist
        _ ≤ 32 / (η ^ 4 * (α₀ * (N : ℝ) / 16)) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            exact mul_le_mul_of_nonneg_left hHsq_ge (by positivity)
        _ = (512 / (α₀ * η ^ 4)) / (N : ℝ) := by
            field_simp [hα₀.ne', hη0.ne', hNpos.ne']; ring
        _ ≤ D_approx / (N : ℝ) := by
            apply div_le_div_of_nonneg_right _ hNpos.le
            simp only [D_approx]
            apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hdist_P : |(r : ℝ) - (P : ℝ) * ((a : ℝ) / (q' : ℝ))| ≤ (R_rad : ℝ) := by
      have hmul : (r : ℝ) - (P : ℝ) * ((a : ℝ) / (q' : ℝ)) =
          (P : ℝ) * ((r : ℝ) / (P : ℝ) - (a : ℝ) / (q' : ℝ)) := by
        field_simp [hPR_pos.ne']
      rw [hmul, abs_mul, abs_of_pos hPR_pos]
      calc (P : ℝ) * |(r : ℝ) / (P : ℝ) - (a : ℝ) / (q' : ℝ)|
          ≤ (P : ℝ) * (32 / (η ^ 4 * (H : ℝ) ^ 2)) := by gcongr
        _ = (32 / η ^ 4) * ((P : ℝ) / (H : ℝ) ^ 2) := by ring
        _ ≤ (32 / η ^ 4) * (48 / α₀) := by gcongr
        _ = D_approx := by simp only [D_approx]; field_simp [hα₀.ne', hη0.ne']; ring
        _ ≤ (R_rad : ℝ) := Nat.le_ceil D_approx
    exact ⟨q', a, hq'1, hq'Q, ha_lo, ha_hi, hdist_N, hdist_P⟩
  have hB_card : B.card ≤ C_B := by
    let Pairs := (Finset.Icc 1 Q_bound) ×ˢ (Finset.Icc (-(Q_bound : ℤ)) (2 * (Q_bound : ℤ)))
    have hcov : B ⊆ Pairs.biUnion (fun p =>
        B.filter (fun r : ℕ => |(r : ℝ) - (P : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))| ≤ (R_rad : ℝ))) := by
      intro r hr
      obtain ⟨q', a, hq'1, hq'Q, ha_lo, ha_hi, _, hdist_P⟩ := hB_weyl r hr
      rw [Finset.mem_biUnion]
      refine ⟨(q', a), ?_, Finset.mem_filter.mpr ⟨hr, hdist_P⟩⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq'1, hq'Q⟩, Finset.mem_Icc.mpr ⟨ha_lo, ha_hi⟩⟩
    calc B.card
        ≤ (Pairs.biUnion (fun p =>
            B.filter (fun r : ℕ => |(r : ℝ) - (P : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))| ≤ (R_rad : ℝ)))).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ p ∈ Pairs,
            (B.filter (fun r : ℕ => |(r : ℝ) - (P : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))| ≤ (R_rad : ℝ))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Pairs, (2 * R_rad + 1) := Finset.sum_le_sum fun p _ =>
          card_near_center_le _ ((P : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) R_rad
            (fun r hr => (Finset.mem_filter.mp hr).2)
      _ = Pairs.card * (2 * R_rad + 1) := by simp
      _ = C_B := by
          have hPcard : Pairs.card = Q_bound * (3 * Q_bound + 1) := by
            rw [Finset.card_product]
            simp only [Nat.card_Icc, Int.card_Icc]
            have h1 : (2 * (Q_bound : ℤ) + 1 - -(Q_bound : ℤ)).toNat = 3 * Q_bound + 1 := by omega
            rw [h1, Nat.add_sub_cancel]
          simp only [C_B, hPcard]
  have hB_sum' : α₀ * (N : ℝ) ≤ ∑ r ∈ B, ‖dft P f r‖ := hB_sum
  have hB_ne : B.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hB_sum'
    linarith [mul_pos hα₀ hNpos]
  obtain ⟨r₀, hr₀B, hr₀_max⟩ : ∃ r₀ ∈ B, (α₀ / (C_B : ℝ)) * (N : ℝ) ≤ ‖dft P f r₀‖ := by
    by_contra hall
    push Not at hall
    have hlt : ∑ r ∈ B, ‖dft P f r‖ < ∑ _r ∈ B, ((α₀ / (C_B : ℝ)) * (N : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hB_ne hall
    simp only [Finset.sum_const, nsmul_eq_mul] at hlt
    have hB_le : (B.card : ℝ) ≤ (C_B : ℝ) := by exact_mod_cast hB_card
    have hCB_mul : (B.card : ℝ) * ((α₀ / (C_B : ℝ)) * (N : ℝ)) ≤ α₀ * (N : ℝ) := by
      calc (B.card : ℝ) * ((α₀ / (C_B : ℝ)) * (N : ℝ))
          ≤ (C_B : ℝ) * ((α₀ / (C_B : ℝ)) * (N : ℝ)) := by gcongr
        _ = α₀ * (N : ℝ) := by field_simp [(show (C_B : ℝ) ≠ 0 by positivity)]
    linarith
  obtain ⟨q', a, hq'1, hq'Q, _, _, hdist_N, _⟩ := hB_weyl r₀ hr₀B
  exact ⟨r₀, q', a, hq'1, hq'Q, hr₀_max, hdist_N⟩

/-- Step C of density increment: from a single major-arc frequency with large `‖f̂(r₀)‖`,
pass to a progression of step `q'²` with density increment `+ γ / 4`. -/
lemma prog_density_increment {N Q_bound r₀ q' : ℕ} {a : ℤ} {A : Finset ℕ}
    {γ D_approx : ℝ}
    (hN1 : 1 ≤ N) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hD1 : 1 ≤ D_approx)
    (hq'1 : 1 ≤ q') (hq'Q : q' ≤ Q_bound)
    (hA : A ⊆ Finset.range N)
    (hfree : ∀ x ∈ A, ∀ h : ℕ, 1 ≤ h → x + h ^ 2 ∉ A)
    (hN_c : 2 / (γ / (16 * Real.pi * D_approx * (Q_bound : ℝ) ^ 2)) ≤ (N : ℝ))
    (hbig : γ * (N : ℝ) ≤
      ‖dft (2 * N + 1)
        (fun x => ((if x < N then (if x ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / (N : ℝ) else 0 : ℝ) : ℂ))
        r₀‖)
    (hdist : |(r₀ : ℝ) / ((2 * N + 1 : ℕ) : ℝ) - (a : ℝ) / (q' : ℝ)| ≤ D_approx / (N : ℝ)) :
    let c_step : ℝ := γ / (16 * Real.pi * D_approx * (Q_bound : ℝ) ^ 2)
    ∃ M' : ℕ, ∃ A₁ : Finset ℕ,
      (c_step / 2) * (N : ℝ) ≤ (M' : ℝ) ∧
      A₁ ⊆ Finset.range M' ∧
      ((A.card : ℝ) / (N : ℝ) + γ / 4) * (M' : ℝ) ≤ (A₁.card : ℝ) ∧
      (∀ x ∈ A₁, ∀ h : ℕ, 1 ≤ h → x + h ^ 2 ∉ A₁) := by
  classical
  intro c_step
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hQ_pos : 1 ≤ Q_bound := le_trans hq'1 hq'Q
  have hD_pos : 0 < D_approx := by linarith
  have hc_step0 : 0 < c_step := by have := Real.pi_pos; positivity
  let P : ℕ := 2 * N + 1
  let α_act : ℝ := (A.card : ℝ) / (N : ℝ)
  have hact_ge0 : 0 ≤ α_act := by positivity
  have hact_le_1 : α_act ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast (show A.card ≤ N by simpa using Finset.card_le_card hA)
  let fR : ℕ → ℝ := fun x => if x < N then (if x ∈ A then (1 : ℝ) else 0) - α_act else 0
  let f : ℕ → ℂ := fun x => (fR x : ℂ)
  have hf_zero_sum : ∑ x ∈ Finset.range N, fR x = 0 := by
    have h1 : ∑ x ∈ Finset.range N, fR x =
        (∑ x ∈ Finset.range N, if x ∈ A then (1 : ℝ) else 0) - ∑ _x ∈ Finset.range N, α_act := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => by simp [fR, Finset.mem_range.mp hx]
    rw [h1]
    have h2 : (∑ x ∈ Finset.range N, if x ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA]; simp
    rw [h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [α_act]; field_simp [hNpos.ne']; ring
  let s : ℕ := q' ^ 2
  have hs1 : 1 ≤ s := Nat.one_le_pow 2 q' hq'1
  have hs_le : (s : ℝ) ≤ (Q_bound : ℝ) ^ 2 := by
    exact_mod_cast (Nat.pow_le_pow_left hq'Q 2)
  let M' : ℕ := Nat.floor (c_step * (N : ℝ))
  have hcN_ge2 : 2 ≤ c_step * (N : ℝ) := by
    rwa [div_le_iff₀ hc_step0, mul_comm] at hN_c
  have hM'_ge2 : 2 ≤ M' := Nat.le_floor hcN_ge2
  have hM'_pos : 1 ≤ M' := by omega
  have hM'_le : (M' : ℝ) ≤ c_step * (N : ℝ) := Nat.floor_le (by positivity)
  have hM'_ge : (c_step / 2) * (N : ℝ) ≤ (M' : ℝ) := by
    have hlt : c_step * (N : ℝ) < (M' : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (M' : ℝ) + 1 ≤ 2 * (M' : ℝ) := by
      have : (2 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM'_ge2
      linarith
    linarith
  let W : ℕ := s * M'
  have hW_pos : 1 ≤ W := Nat.mul_pos hs1 hM'_pos
  have hW_ub : (W : ℝ) ≤ (γ / 8) * (N : ℝ) := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h16 : (8 : ℝ) ≤ 16 * Real.pi * D_approx := by nlinarith
    have hQ2pos : (0 : ℝ) < (Q_bound : ℝ) ^ 2 := by positivity
    calc (W : ℝ) = (s : ℝ) * (M' : ℝ) := by simp only [W]; push_cast; rfl
      _ ≤ (Q_bound : ℝ) ^ 2 * (c_step * (N : ℝ)) := by gcongr
      _ = (γ / (16 * Real.pi * D_approx)) * (N : ℝ) := by
          simp only [c_step]
          field_simp [hQ2pos.ne', Real.pi_ne_zero, hD_pos.ne']
      _ ≤ (γ / 8) * (N : ℝ) := by gcongr
  let T : ℕ := N / W
  have hTW_le : T * W ≤ N := Nat.div_mul_le_self N W
  have hrem_R : ((N - T * W : ℕ) : ℝ) ≤ (γ / 8) * (N : ℝ) := by
    have hrem_lt : N - T * W < W := by
      have h1 : N - T * W = N % W := by
        have hdm := Nat.div_add_mod N W
        have hdm' : T * W + N % W = N := by
          change N / W * W + N % W = N
          linarith
        omega
      rw [h1]; exact Nat.mod_lt N hW_pos
    have : ((N - T * W : ℕ) : ℝ) ≤ (W : ℝ) := by exact_mod_cast hrem_lt.le
    linarith
  have hT_pos : 1 ≤ T := by
    have hWN : W ≤ N := by exact_mod_cast (show (W : ℝ) ≤ (N : ℝ) by nlinarith)
    exact Nat.div_pos hWN hW_pos
  set θ₀ : ℝ := (r₀ : ℝ) / (P : ℝ)
  set δ₀ : ℝ := θ₀ - (a : ℝ) / (q' : ℝ)
  have hphase_var : ∀ (x₀ m : ℕ), m < M' →
      ‖e (θ₀ * ((x₀ + s * m : ℕ) : ℝ)) - e (θ₀ * (x₀ : ℝ))‖ ≤ γ / 8 := by
    intro x₀ m hm
    have harg : θ₀ * ((x₀ + s * m : ℕ) : ℝ) =
        θ₀ * (x₀ : ℝ) + δ₀ * ((s * m : ℕ) : ℝ) + ((a * (q' : ℤ) * (m : ℤ) : ℤ) : ℝ) := by
      have hq'ne : (q' : ℝ) ≠ 0 := by positivity
      simp only [δ₀, s]; push_cast; field_simp [hq'ne]; ring
    rw [harg, e_add_int, e_add]
    have hfact : e (θ₀ * (x₀ : ℝ)) * e (δ₀ * ((s * m : ℕ) : ℝ)) - e (θ₀ * (x₀ : ℝ)) =
        e (θ₀ * (x₀ : ℝ)) * (e (δ₀ * ((s * m : ℕ) : ℝ)) - 1) := by ring
    rw [hfact, norm_mul, norm_e, one_mul]
    calc ‖e (δ₀ * ((s * m : ℕ) : ℝ)) - 1‖
        ≤ 2 * Real.pi * |δ₀ * ((s * m : ℕ) : ℝ)| := norm_e_sub_one_le _
      _ = 2 * Real.pi * (|δ₀| * ((s : ℝ) * (m : ℝ))) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (s * m) : (0 : ℝ) ≤ ((s * m : ℕ) : ℝ))]
          push_cast; rfl
      _ ≤ 2 * Real.pi * ((D_approx / (N : ℝ)) * ((Q_bound : ℝ) ^ 2 * (M' : ℝ))) := by
          have hmR : (m : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hm.le
          have h1 : (s : ℝ) * (m : ℝ) ≤ (Q_bound : ℝ) ^ 2 * (M' : ℝ) := by gcongr
          have h2 : |δ₀| * ((s : ℝ) * (m : ℝ)) ≤
              (D_approx / (N : ℝ)) * ((Q_bound : ℝ) ^ 2 * (M' : ℝ)) :=
            mul_le_mul hdist h1 (by positivity) (by positivity)
          nlinarith [Real.pi_pos]
      _ ≤ 2 * Real.pi * ((D_approx / (N : ℝ)) * ((Q_bound : ℝ) ^ 2 * (c_step * (N : ℝ)))) := by
          have := Real.pi_pos; gcongr
      _ = γ / 8 := by
          simp only [c_step]
          have hQ2ne : (Q_bound : ℝ) ^ 2 ≠ 0 := by positivity
          field_simp [Real.pi_ne_zero, hD_pos.ne', hNpos.ne', hQ2ne]; ring
  have hdft_f_rangeN : dft P f r₀ = ∑ x ∈ Finset.range N, f x * e (θ₀ * (x : ℝ)) := by
    unfold dft
    have hrew : ∑ x ∈ Finset.range P, f x * e ((r₀ : ℝ) * (x : ℝ) / (P : ℝ)) =
        ∑ x ∈ Finset.range P, f x * e (θ₀ * (x : ℝ)) :=
      Finset.sum_congr rfl fun x _ => by congr 1; simp only [θ₀]; ring
    rw [hrew]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro x _ hxN
    have : ¬ x < N := by simpa [Finset.mem_range] using hxN
    simp [f, fR, this]
  have hsplit_N : ∑ x ∈ Finset.range N, f x * e (θ₀ * (x : ℝ)) =
      (∑ x ∈ Finset.range (T * W), f x * e (θ₀ * (x : ℝ))) +
      (∑ x ∈ Finset.Ico (T * W) N, f x * e (θ₀ * (x : ℝ))) := by
    have hunion : Finset.range N = Finset.range (T * W) ∪ Finset.Ico (T * W) N := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (T * W)) (Finset.Ico (T * W) N) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
  have hfR_abs_le1 : ∀ x : ℕ, |fR x| ≤ 1 := fun x => by
    simp only [fR]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hf_norm_le1 : ∀ x : ℕ, ‖f x‖ ≤ 1 := fun x => by simpa [f] using hfR_abs_le1 x
  have hrem_norm : ‖∑ x ∈ Finset.Ico (T * W) N, f x * e (θ₀ * (x : ℝ))‖ ≤ (γ / 8) * (N : ℝ) := by
    calc ‖∑ x ∈ Finset.Ico (T * W) N, f x * e (θ₀ * (x : ℝ))‖
        ≤ ∑ x ∈ Finset.Ico (T * W) N, ‖f x * e (θ₀ * (x : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ Finset.Ico (T * W) N, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          rw [norm_mul, norm_e, mul_one]; exact hf_norm_le1 x
      _ = ((N - T * W : ℕ) : ℝ) := by simp [Nat.card_Ico]
      _ ≤ (γ / 8) * (N : ℝ) := hrem_R
  let Sprog : ℕ → ℕ → ℝ := fun t u => ∑ m ∈ Finset.range M', fR (t * W + u + s * m)
  have hsum_abs_ge : (3 / 4) * γ * (N : ℝ) ≤
      ∑ t ∈ Finset.range T, ∑ u ∈ Finset.range s, |Sprog t u| := by
    have hTW_lb : (7 / 8) * γ * (N : ℝ) ≤
        ‖∑ x ∈ Finset.range (T * W), f x * e (θ₀ * (x : ℝ))‖ := by
      have htri : ‖dft P f r₀‖ ≤
          ‖∑ x ∈ Finset.range (T * W), f x * e (θ₀ * (x : ℝ))‖ +
          ‖∑ x ∈ Finset.Ico (T * W) N, f x * e (θ₀ * (x : ℝ))‖ := by
        rw [hdft_f_rangeN, hsplit_N]; exact norm_add_le _ _
      linarith
    have happrox_prog : ∀ t ∈ Finset.range T, ∀ u ∈ Finset.range s,
        ‖∑ m ∈ Finset.range M', f (t * W + u + s * m) * e (θ₀ * ((t * W + u + s * m : ℕ) : ℝ))‖ ≤
        |Sprog t u| + (M' : ℝ) * (γ / 8) := by
      intro t _ u _
      set x₀ := t * W + u
      have hdiff_eq :
          (∑ m ∈ Finset.range M', f (x₀ + s * m) * e (θ₀ * ((x₀ + s * m : ℕ) : ℝ))) =
          (e (θ₀ * (x₀ : ℝ)) * ((Sprog t u : ℝ) : ℂ)) +
          ∑ m ∈ Finset.range M',
            f (x₀ + s * m) * (e (θ₀ * ((x₀ + s * m : ℕ) : ℝ)) - e (θ₀ * (x₀ : ℝ))) := by
        have hS : e (θ₀ * (x₀ : ℝ)) * ((Sprog t u : ℝ) : ℂ) =
            ∑ m ∈ Finset.range M', f (x₀ + s * m) * e (θ₀ * (x₀ : ℝ)) := by
          simp only [Sprog, x₀, Complex.ofReal_sum, Finset.mul_sum, f]
          exact Finset.sum_congr rfl fun m _ => by ring
        rw [hS, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [hdiff_eq]
      calc ‖e (θ₀ * (x₀ : ℝ)) * ((Sprog t u : ℝ) : ℂ) +
              ∑ m ∈ Finset.range M',
                f (x₀ + s * m) * (e (θ₀ * ((x₀ + s * m : ℕ) : ℝ)) - e (θ₀ * (x₀ : ℝ)))‖
          ≤ ‖e (θ₀ * (x₀ : ℝ)) * ((Sprog t u : ℝ) : ℂ)‖ +
              ‖∑ m ∈ Finset.range M',
                f (x₀ + s * m) * (e (θ₀ * ((x₀ + s * m : ℕ) : ℝ)) - e (θ₀ * (x₀ : ℝ)))‖ :=
            norm_add_le _ _
        _ ≤ |Sprog t u| + ∑ m ∈ Finset.range M',
              ‖f (x₀ + s * m) * (e (θ₀ * ((x₀ + s * m : ℕ) : ℝ)) - e (θ₀ * (x₀ : ℝ)))‖ := by
            rw [norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]
            gcongr; exact norm_sum_le _ _
        _ ≤ |Sprog t u| + ∑ _m ∈ Finset.range M', (γ / 8) := by
            gcongr with m hm
            rw [norm_mul]
            calc ‖f (x₀ + s * m)‖ * ‖e (θ₀ * ((x₀ + s * m : ℕ) : ℝ)) - e (θ₀ * (x₀ : ℝ))‖
                ≤ 1 * (γ / 8) := mul_le_mul (hf_norm_le1 _) (hphase_var x₀ m (Finset.mem_range.mp hm))
                  (norm_nonneg _) zero_le_one
              _ = γ / 8 := one_mul _
        _ = |Sprog t u| + (M' : ℝ) * (γ / 8) := by simp
    have hTW_ub : ‖∑ x ∈ Finset.range (T * W), f x * e (θ₀ * (x : ℝ))‖ ≤
        (∑ t ∈ Finset.range T, ∑ u ∈ Finset.range s, |Sprog t u|) +
        (T : ℝ) * (s : ℝ) * (M' : ℝ) * (γ / 8) := by
      calc ‖∑ x ∈ Finset.range (T * W), f x * e (θ₀ * (x : ℝ))‖
          = ‖∑ t ∈ Finset.range T, ∑ u ∈ Finset.range s,
              ∑ m ∈ Finset.range M',
                f (t * W + u + s * m) * e (θ₀ * ((t * W + u + s * m : ℕ) : ℝ))‖ := by
            rw [show T * W = T * (s * M') from rfl, sum_range_prog_decomp]
        _ ≤ ∑ t ∈ Finset.range T, ‖∑ u ∈ Finset.range s,
              ∑ m ∈ Finset.range M',
                f (t * W + u + s * m) * e (θ₀ * ((t * W + u + s * m : ℕ) : ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ t ∈ Finset.range T, ∑ u ∈ Finset.range s,
              ‖∑ m ∈ Finset.range M',
                f (t * W + u + s * m) * e (θ₀ * ((t * W + u + s * m : ℕ) : ℝ))‖ :=
            Finset.sum_le_sum fun t _ => norm_sum_le _ _
        _ ≤ ∑ t ∈ Finset.range T, ∑ u ∈ Finset.range s, (|Sprog t u| + (M' : ℝ) * (γ / 8)) :=
            Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun u hu => happrox_prog t ht u hu
        _ = (∑ t ∈ Finset.range T, ∑ u ∈ Finset.range s, |Sprog t u|) +
              (T : ℝ) * (s : ℝ) * (M' : ℝ) * (γ / 8) := by
            simp [Finset.sum_add_distrib, Finset.sum_const]; ring
    have hTsM_le : (T : ℝ) * (s : ℝ) * (M' : ℝ) ≤ (N : ℝ) := by
      have hR : ((T * (s * M') : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hTW_le
      push_cast at hR; linarith
    nlinarith
  have hsum_raw_ge : -((γ / 8) * (N : ℝ)) ≤
      ∑ t ∈ Finset.range T, ∑ u ∈ Finset.range s, Sprog t u := by
    have h1 : ∑ t ∈ Finset.range T, ∑ u ∈ Finset.range s, Sprog t u =
        ∑ x ∈ Finset.range (T * W), fR x := (sum_range_prog_decomp T s M' fR).symm
    have hsplitR : ∑ x ∈ Finset.range N, fR x =
        (∑ x ∈ Finset.range (T * W), fR x) + (∑ x ∈ Finset.Ico (T * W) N, fR x) := by
      have hunion : Finset.range N = Finset.range (T * W) ∪ Finset.Ico (T * W) N := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (T * W)) (Finset.Ico (T * W) N) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj]
    have hremR : |∑ x ∈ Finset.Ico (T * W) N, fR x| ≤ (γ / 8) * (N : ℝ) := by
      calc |∑ x ∈ Finset.Ico (T * W) N, fR x|
          ≤ ∑ x ∈ Finset.Ico (T * W) N, |fR x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ Finset.Ico (T * W) N, (1 : ℝ) := Finset.sum_le_sum fun x _ => hfR_abs_le1 x
        _ = ((N - T * W : ℕ) : ℝ) := by simp [Nat.card_Ico]
        _ ≤ (γ / 8) * (N : ℝ) := hrem_R
    rw [h1]
    have hle := (abs_le.mp hremR).2
    linarith
  have hsum_pos_ge : (1 / 2) * γ * ((T : ℝ) * (s : ℝ) * (M' : ℝ)) ≤
      ∑ t ∈ Finset.range T, ∑ u ∈ Finset.range s, (|Sprog t u| + Sprog t u) := by
    have hadd : (5 / 8) * γ * (N : ℝ) ≤
        ∑ t ∈ Finset.range T, ∑ u ∈ Finset.range s, (|Sprog t u| + Sprog t u) := by
      simp_rw [Finset.sum_add_distrib]; linarith
    have hTsM_le : (T : ℝ) * (s : ℝ) * (M' : ℝ) ≤ (N : ℝ) := by
      have hR : ((T * (s * M') : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hTW_le
      push_cast at hR; linarith
    nlinarith
  obtain ⟨t₀, ht₀, u₀, hu₀, hwin⟩ :
      ∃ t₀ ∈ Finset.range T, ∃ u₀ ∈ Finset.range s,
        (1 / 2) * γ * (M' : ℝ) ≤ |Sprog t₀ u₀| + Sprog t₀ u₀ := by
    by_contra hall
    push Not at hall
    have hTne : (Finset.range T).Nonempty := ⟨0, Finset.mem_range.mpr hT_pos⟩
    have hsne : (Finset.range s).Nonempty := ⟨0, Finset.mem_range.mpr hs1⟩
    have hlt : ∑ t ∈ Finset.range T, ∑ u ∈ Finset.range s, (|Sprog t u| + Sprog t u) <
        ∑ _t ∈ Finset.range T, ∑ _u ∈ Finset.range s, ((1 / 2) * γ * (M' : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hTne fun t ht =>
        Finset.sum_lt_sum_of_nonempty hsne fun u hu => hall t ht u hu
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    linarith
  have hS_win : (γ / 4) * (M' : ℝ) ≤ Sprog t₀ u₀ := by
    have hpos_rhs : 0 < (1 / 2) * γ * (M' : ℝ) := by positivity
    have hSpos : 0 < Sprog t₀ u₀ := by
      by_contra hle
      push Not at hle
      have : |Sprog t₀ u₀| + Sprog t₀ u₀ = 0 := by rw [abs_of_nonpos hle]; ring
      linarith
    rw [abs_of_pos hSpos] at hwin
    linarith
  let x₀ : ℕ := t₀ * W + u₀
  let A₁ : Finset ℕ := (Finset.range M').filter (fun m => x₀ + s * m ∈ A)
  refine ⟨M', A₁, hM'_ge, Finset.filter_subset _ _, ?_, ?_⟩
  · have ht₀T : t₀ < T := Finset.mem_range.mp ht₀
    have hu₀s : u₀ < s := Finset.mem_range.mp hu₀
    have hS_eq : Sprog t₀ u₀ = (A₁.card : ℝ) - α_act * (M' : ℝ) := by
      have hltN : ∀ m ∈ Finset.range M', x₀ + s * m < N := by
        intro m hm
        have hmM : m < M' := Finset.mem_range.mp hm
        have h1 : u₀ + s * m < W := by
          have hsm : s * m + s ≤ s * M' := by
            calc s * m + s = s * (m + 1) := by ring
              _ ≤ s * M' := Nat.mul_le_mul_left s (Nat.succ_le_of_lt hmM)
          change u₀ + s * m < s * M'; omega
        have h2 : t₀ * W + W ≤ T * W := by
          calc t₀ * W + W = (t₀ + 1) * W := by ring
            _ ≤ T * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt ht₀T)
        change t₀ * W + u₀ + s * m < N; omega
      have h1 : Sprog t₀ u₀ =
          (∑ m ∈ Finset.range M', if x₀ + s * m ∈ A then (1 : ℝ) else 0) -
          ∑ _m ∈ Finset.range M', α_act := by
        simp only [Sprog]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hlt' : t₀ * W + u₀ + s * m < N := hltN m hm
        simp [fR, x₀, hlt']
      rw [h1]
      have h2 : (∑ m ∈ Finset.range M', if x₀ + s * m ∈ A then (1 : ℝ) else 0) = (A₁.card : ℝ) := by
        simp [A₁, Finset.sum_boole]
      rw [h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hS_eq] at hS_win
    change (α_act + γ / 4) * (M' : ℝ) ≤ (A₁.card : ℝ)
    linarith
  · intro m₁ hm₁ h hh1 hm₂
    have h1 : x₀ + s * m₁ ∈ A := (Finset.mem_filter.mp hm₁).2
    have h2 : x₀ + s * (m₁ + h ^ 2) ∈ A := (Finset.mem_filter.mp hm₂).2
    have heq : (x₀ + s * m₁) + (q' * h) ^ 2 = x₀ + s * (m₁ + h ^ 2) := by
      simp only [s]; ring
    rw [← heq] at h2
    exact hfree (x₀ + s * m₁) h1 (q' * h) (Nat.mul_pos hq'1 hh1) h2

/-- Core density increment lemma combining Steps A, B, and C. -/
lemma density_increment {α₀ : ℝ} (hα₀ : 0 < α₀) (hα₁ : α₀ ≤ 1) :
    ∃ δ_inc : ℝ, 0 < δ_inc ∧
    ∃ c_len : ℝ, 0 < c_len ∧
    ∃ N_min : ℕ, 1 ≤ N_min ∧
      ∀ (N : ℕ) (A : Finset ℕ) (α : ℝ),
        N_min ≤ N →
        A ⊆ Finset.range N →
        α₀ ≤ α →
        α * (N : ℝ) ≤ (A.card : ℝ) →
        (∀ x ∈ A, ∀ h : ℕ, 1 ≤ h → x + h ^ 2 ∉ A) →
        ∃ M' : ℕ, ∃ A₁ : Finset ℕ,
          c_len * (N : ℝ) ≤ (M' : ℝ) ∧
          A₁ ⊆ Finset.range M' ∧
          (α + δ_inc) * (M' : ℝ) ≤ (A₁.card : ℝ) ∧
          (∀ x ∈ A₁, ∀ h : ℕ, 1 ≤ h → x + h ^ 2 ∉ A₁) := by
  let η : ℝ := α₀ ^ 2 / 4
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    have : α₀ ^ 2 ≤ 1 := by nlinarith
    simp only [η]; linarith
  let Q_bound : ℕ := Nat.floor (8 / η ^ 2)
  have hQ_pos : 1 ≤ Q_bound := by
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ (by positivity)]
    have : η ^ 2 ≤ 1 := by nlinarith
    linarith
  let D_approx : ℝ := 1536 / (α₀ * η ^ 4)
  have hD_ge1 : 1 ≤ D_approx := by
    rw [le_div_iff₀ (by positivity)]
    have hη2 : η ^ 2 ≤ 1 := by nlinarith
    have hη4 : η ^ 4 ≤ 1 := by
      have hsq0 : 0 ≤ η ^ 2 := sq_nonneg η
      nlinarith
    nlinarith
  let R_rad : ℕ := Nat.ceil D_approx
  let C_B : ℕ := Q_bound * (3 * Q_bound + 1) * (2 * R_rad + 1)
  have hCB_pos : 1 ≤ C_B := Nat.mul_pos (Nat.mul_pos hQ_pos (by omega)) (by omega)
  let γ : ℝ := α₀ / (C_B : ℝ)
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (C_B : ℝ) := by exact_mod_cast hCB_pos
    linarith
  let c_step : ℝ := γ / (16 * Real.pi * D_approx * (Q_bound : ℝ) ^ 2)
  have hc_step0 : 0 < c_step := by have := Real.pi_pos; positivity
  let H_req : ℝ := (400 / η ^ 2) ^ 2 + 1
  let N_min : ℕ := max 1 (max (Nat.ceil (4 * H_req ^ 2 / α₀)) (Nat.ceil (2 / c_step)))
  refine ⟨γ / 4, by positivity, c_step / 2, by positivity, N_min, le_max_left _ _, ?_⟩
  intro N A α hN hA hα_ge hcard hfree
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_H : 4 * H_req ^ 2 / α₀ ≤ (N : ℝ) := by
    have h1 : Nat.ceil (4 * H_req ^ 2 / α₀) ≤ N :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hN_c : 2 / c_step ≤ (N : ℝ) := by
    have h1 : Nat.ceil (2 / c_step) ≤ N :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  let H : ℕ := Nat.floor (Real.sqrt (α₀ * (N : ℝ) / 4))
  have hsqrt_ge : H_req ≤ Real.sqrt (α₀ * (N : ℝ) / 4) := by
    have h1 : H_req ^ 2 ≤ α₀ * (N : ℝ) / 4 := by
      have := (div_le_iff₀ hα₀).mp hN_H; linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hH_weyl : (400 / η ^ 2) ^ 2 ≤ (H : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt (α₀ * (N : ℝ) / 4))
    simp only [H_req] at hsqrt_ge
    linarith
  have hH_ge_2 : (2 : ℝ) ≤ (H : ℝ) := by
    have : (400 : ℝ) ≤ 400 / η ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : η ^ 2 ≤ 1 := by nlinarith
      nlinarith
    nlinarith
  have hH1 : 1 ≤ H := by exact_mod_cast (show (1 : ℝ) ≤ (H : ℝ) by linarith)
  have hHsq_le : ((H ^ 2 : ℕ) : ℝ) ≤ α₀ * (N : ℝ) / 4 := by
    have h1 : (H : ℝ) ≤ Real.sqrt (α₀ * (N : ℝ) / 4) := Nat.floor_le (by positivity)
    have h2 : (H : ℝ) ^ 2 ≤ (Real.sqrt (α₀ * (N : ℝ) / 4)) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (by positivity)] at h2
    exact_mod_cast h2
  have hHsq_lt_N : H ^ 2 < N := by
    exact_mod_cast (show ((H ^ 2 : ℕ) : ℝ) < (N : ℝ) by nlinarith)
  have hHsq_ge : α₀ * (N : ℝ) / 16 ≤ (H : ℝ) ^ 2 := by
    have hlt : Real.sqrt (α₀ * (N : ℝ) / 4) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2H : Real.sqrt (α₀ * (N : ℝ) / 4) ≤ 2 * (H : ℝ) := by linarith
    have hsq : (Real.sqrt (α₀ * (N : ℝ) / 4)) ^ 2 ≤ (2 * (H : ℝ)) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hα₀_card : α₀ * (N : ℝ) ≤ (A.card : ℝ) := by nlinarith
  have hB_sum := dft_large_freq_sum hα₀ hN1 hH1 hA hα₀_card hHsq_le hHsq_lt_N hfree
  obtain ⟨r₀, q', a, hq'1, hq'Q, hr₀_big, hdist⟩ :=
    major_arc_large_freq hα₀ hα₁ hN1 hH_weyl hHsq_ge hB_sum
  obtain ⟨M', A₁, hM'_ge, hA₁_sub, hA₁_card, hA₁_free⟩ :=
    prog_density_increment hN1 hγ0 hγ1 hD_ge1 hq'1 hq'Q hA hfree hN_c hr₀_big hdist
  have hα_le_act : α ≤ (A.card : ℝ) / (N : ℝ) := by rw [le_div_iff₀ hNpos]; exact hcard
  refine ⟨M', A₁, hM'_ge, hA₁_sub, ?_, hA₁_free⟩
  nlinarith

/-- Fixed-window Furstenberg–Sárközy theorem obtained by iterating `density_increment`. -/
lemma sarkozy_window {α₀ : ℝ} (hα₀ : 0 < α₀) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ A : Finset ℕ, A ⊆ Finset.range M → α₀ * (M : ℝ) ≤ (A.card : ℝ) →
      ∃ x ∈ A, ∃ h : ℕ, 1 ≤ h ∧ x + h ^ 2 ∈ A := by
  by_cases hα₁ : α₀ ≤ 1
  · obtain ⟨δ_inc, hδ, c_len, hc, N_min, hNmin, hstep⟩ := density_increment hα₀ hα₁
    let reqN : ℕ → ℕ := Nat.rec (max N_min 1)
      (fun _ prev => max N_min (Nat.ceil ((prev : ℝ) / c_len)))
    have hreq_ge1 : ∀ k, 1 ≤ reqN k := by
      intro k
      cases k with
      | zero => exact le_max_right _ _
      | succ k => exact le_trans hNmin (le_max_left _ _)
    have hiter : ∀ k : ℕ, ∀ (N : ℕ) (A : Finset ℕ) (α : ℝ),
        reqN k ≤ N → A ⊆ Finset.range N → α₀ ≤ α → α * (N : ℝ) ≤ (A.card : ℝ) →
        (∀ x ∈ A, ∀ h : ℕ, 1 ≤ h → x + h ^ 2 ∉ A) →
        α + (k : ℝ) * δ_inc ≤ 1 := by
      intro k
      induction k with
      | zero =>
        intro N A α hN hA _ hcard _
        have hN1 : 1 ≤ N := le_trans (hreq_ge1 0) hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
        have hle : (A.card : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (show A.card ≤ N by simpa using Finset.card_le_card hA)
        simp only [Nat.cast_zero, zero_mul, add_zero]
        nlinarith
      | succ k ih =>
        intro N A α hN hA hα hcard hfree
        have hN_min : N_min ≤ N := le_trans (le_max_left _ _) hN
        have hN_prev : (Nat.cast (reqN k) : ℝ) / c_len ≤ (N : ℝ) := by
          have h1 : Nat.ceil ((Nat.cast (reqN k) : ℝ) / c_len) ≤ N := le_trans (le_max_right _ _) hN
          exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
        obtain ⟨M', A₁, hM'_ge, hA₁_sub, hA₁_card, hA₁_free⟩ :=
          hstep N A α hN_min hA hα hcard hfree
        have hM'_req : reqN k ≤ M' := by
          have h1 : (Nat.cast (reqN k) : ℝ) ≤ c_len * (N : ℝ) := by
            rwa [div_le_iff₀ hc, mul_comm] at hN_prev
          have h2 : (Nat.cast (reqN k) : ℝ) ≤ (M' : ℝ) := h1.trans hM'_ge
          exact_mod_cast h2
        have hrec := ih M' A₁ (α + δ_inc) hM'_req hA₁_sub (by linarith) hA₁_card hA₁_free
        push_cast
        linarith
    let K : ℕ := Nat.floor (1 / δ_inc) + 1
    refine ⟨reqN K, hreq_ge1 K, ?_⟩
    intro A hA hcard
    by_contra hnone
    push Not at hnone
    have hle1 := hiter K (reqN K) A α₀ le_rfl hA le_rfl hcard hnone
    have hKgt : 1 / δ_inc < (K : ℝ) := by
      simp only [K]; push_cast; exact Nat.lt_floor_add_one _
    have hKmul : 1 < (K : ℝ) * δ_inc := by rwa [div_lt_iff₀ hδ] at hKgt
    linarith
  · push Not at hα₁
    refine ⟨1, le_rfl, ?_⟩
    intro A hA hcard
    have hle : (A.card : ℝ) ≤ 1 := by
      exact_mod_cast (show A.card ≤ 1 by simpa using Finset.card_le_card hA)
    simp only [Nat.cast_one, mul_one] at hcard
    exfalso
    linarith

end SarkozyProof

/- Section 6: Bounded-step reduction to `H1` (`OMA.solution`) -/

theorem OMA.solution : OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R3.H1 := by
  intro D hD
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  obtain ⟨M, hM1, hM⟩ := SarkozyProof.sarkozy_window (α₀ := 1 / (2 * (D : ℝ))) (by positivity)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  refine ⟨2 * D * M, by nlinarith, ?_⟩
  intro N hN S hS hcard
  let q : ℕ := N / M
  have hqM_le : q * M ≤ N := Nat.div_mul_le_self N M
  let blk : ℕ → Finset ℕ := fun j => S.filter (fun x => j * M ≤ x ∧ x < (j + 1) * M)
  let R : Finset ℕ := S.filter (fun x => q * M ≤ x)
  have hS_cov : S ⊆ (Finset.range q).biUnion blk ∪ R := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_biUnion]
    by_cases hxq : q * M ≤ x
    · right; exact Finset.mem_filter.mpr ⟨hx, hxq⟩
    · left
      refine ⟨x / M, Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨hx, ?_, ?_⟩⟩
      · exact Nat.div_lt_of_lt_mul (by nlinarith)
      · exact Nat.div_mul_le_self x M
      · have := Nat.div_add_mod x M
        have hlt := Nat.mod_lt x hM1
        nlinarith
  have hR_lt : R.card < M := by
    have hsub : R ⊆ Finset.Ico (q * M) N := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      exact Finset.mem_Ico.mpr ⟨hx'.2, Finset.mem_range.mp (hS hx'.1)⟩
    have h1 : R.card ≤ N - q * M := by
      calc R.card ≤ (Finset.Ico (q * M) N).card := Finset.card_le_card hsub
        _ = N - q * M := Nat.card_Ico _ _
    have h2 : N - q * M = N % M := by
      have := Nat.div_add_mod N M
      have hqm : M * q + N % M = N := this
      have hqm' : q * M + N % M = N := by linarith
      omega
    rw [h2] at h1
    exact lt_of_le_of_lt h1 (Nat.mod_lt N hM1)
  have hcard_sum : S.card ≤ (∑ j ∈ Finset.range q, (blk j).card) + R.card := by
    calc S.card ≤ ((Finset.range q).biUnion blk ∪ R).card := Finset.card_le_card hS_cov
      _ ≤ ((Finset.range q).biUnion blk).card + R.card := Finset.card_union_le _ _
      _ ≤ (∑ j ∈ Finset.range q, (blk j).card) + R.card := by
          gcongr; exact Finset.card_biUnion_le
  obtain ⟨j, hjq, hblk_big⟩ :
      ∃ j ∈ Finset.range q, (1 / (2 * (D : ℝ))) * (M : ℝ) ≤ ((blk j).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_le : ∑ j ∈ Finset.range q, ((blk j).card : ℝ) ≤
        (q : ℝ) * ((1 / (2 * (D : ℝ))) * (M : ℝ)) := by
      calc ∑ j ∈ Finset.range q, ((blk j).card : ℝ)
          ≤ ∑ _j ∈ Finset.range q, ((1 / (2 * (D : ℝ))) * (M : ℝ)) :=
            Finset.sum_le_sum fun j hj => (hall j hj).le
        _ = (q : ℝ) * ((1 / (2 * (D : ℝ))) * (M : ℝ)) := by simp
    have hcardR : (S.card : ℝ) ≤ (∑ j ∈ Finset.range q, ((blk j).card : ℝ)) + (R.card : ℝ) := by
      exact_mod_cast hcard_sum
    have hR_ltR : (R.card : ℝ) < (M : ℝ) := by exact_mod_cast hR_lt
    have hqMR : (q : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqM_le
    have h2DM : 2 * (D : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNR : (N : ℝ) ≤ (D : ℝ) * (S.card : ℝ) := by exact_mod_cast hcard
    have hS_lt : (S.card : ℝ) < (N : ℝ) / (D : ℝ) := by
      calc (S.card : ℝ)
          ≤ (∑ j ∈ Finset.range q, ((blk j).card : ℝ)) + (R.card : ℝ) := hcardR
        _ < (q : ℝ) * ((1 / (2 * (D : ℝ))) * (M : ℝ)) + (M : ℝ) := by linarith
        _ = ((q : ℝ) * (M : ℝ)) / (2 * (D : ℝ)) + (M : ℝ) := by ring
        _ ≤ (N : ℝ) / (2 * (D : ℝ)) + (N : ℝ) / (2 * (D : ℝ)) := by
            have h1 : ((q : ℝ) * (M : ℝ)) / (2 * (D : ℝ)) ≤ (N : ℝ) / (2 * (D : ℝ)) := by gcongr
            have h2 : (M : ℝ) ≤ (N : ℝ) / (2 * (D : ℝ)) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            linarith
        _ = (N : ℝ) / (D : ℝ) := by ring
    have h1 : (D : ℝ) * (S.card : ℝ) < (N : ℝ) := by
      rwa [lt_div_iff₀ hDpos, mul_comm] at hS_lt
    linarith
  let A : Finset ℕ := (blk j).image (fun x => x - j * M)
  have hA_sub : A ⊆ Finset.range M := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hx' := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_range]
    have : (j + 1) * M = j * M + M := by ring
    omega
  have hA_card : A.card = (blk j).card := by
    apply Finset.card_image_of_injOn
    intro x₁ hx₁ x₂ hx₂ heq
    dsimp only at heq
    have h1 := (Finset.mem_filter.mp hx₁).2.1
    have h2 := (Finset.mem_filter.mp hx₂).2.1
    omega
  obtain ⟨y, hyA, h, hh1, hyhA⟩ := hM A hA_sub (by rwa [hA_card])
  obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hyA
  obtain ⟨x₂, hx₂, hx₂_eq⟩ := Finset.mem_image.mp hyhA
  have hx₁' := Finset.mem_filter.mp hx₁
  have hx₂' := Finset.mem_filter.mp hx₂
  have hx₂_is : x₂ = x₁ + h ^ 2 := by omega
  have hh_le : h ≤ 2 * D * M := by
    have hsq_lt : h ^ 2 < M := by
      have : x₂ < (j + 1) * M := hx₂'.2.2
      have : (j + 1) * M = j * M + M := by ring
      omega
    have hle_sq : h ≤ h ^ 2 := by nlinarith
    have hM_le : M ≤ 2 * D * M := Nat.le_mul_of_pos_left M (by omega)
    omega
  refine ⟨x₁, hx₁'.1, h, Finset.mem_Icc.mpr ⟨hh1, hh_le⟩, ?_⟩
  rw [← hx₂_is]
  exact hx₂'.1
