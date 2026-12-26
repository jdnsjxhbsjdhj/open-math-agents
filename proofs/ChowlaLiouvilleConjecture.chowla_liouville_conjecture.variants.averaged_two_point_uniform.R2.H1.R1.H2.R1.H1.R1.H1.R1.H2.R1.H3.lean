import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @longvvy

/-!
Proof of `H3`: deterministic far dyadic tail mean-square bound for Dirichlet polynomials
with 1-bounded coefficients on `[X, 2X]` and `T ≥ X`.

We use Gaussian smoothing: on `[t₀ - T / 2, t₀ + T / 2]`, `1 ≤ e · exp(-((t - t₀)/T)²)`.
Expanding `‖D(t)‖²` as a finite double sum, evaluating each Fourier–Gaussian integral
exactly via `fourierIntegral_gaussian`, bounding `|log m - log n| ≥ |m - n| / (2X)`,
and summing the resulting Gaussian decay by telescoping `1/(d(d+1))`.
-/

open Finset MeasureTheory

namespace ChowlaLiouvilleH3Proof

private lemma telescoping_inv_le_one (K : ℕ) :
    ∑ d ∈ Finset.Icc 1 K, (1 / (d : ℝ) - 1 / ((d : ℝ) + 1)) ≤ 1 := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hterm : ∑ d ∈ Finset.Icc 1 (k + 1), (1 / (d : ℝ) - 1 / ((d : ℝ) + 1)) =
        1 - 1 / ((k + 1 : ℕ) + 1 : ℝ) := by
      clear ih
      induction k with
      | zero => norm_num
      | succ j ihj =>
        have hs : Finset.Icc 1 (j + 2) = insert (j + 2) (Finset.Icc 1 (j + 1)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hs, Finset.sum_insert (by simp), ihj]
        push_cast
        ring
    rw [hterm]
    have hpos : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) + 1 : ℝ) := by positivity
    linarith

private lemma exp_neg_sq_div_16_le (d : ℕ) (hd : 1 ≤ d) :
    Real.exp (-((d : ℝ) ^ 2 / 16)) ≤ 32 * (1 / (d : ℝ) - 1 / ((d : ℝ) + 1)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hden_pos : (0 : ℝ) < 1 + (d : ℝ) ^ 2 / 16 := by positivity
  have hexp_ge : 1 + (d : ℝ) ^ 2 / 16 ≤ Real.exp ((d : ℝ) ^ 2 / 16) := by
    linarith [Real.add_one_le_exp ((d : ℝ) ^ 2 / 16)]
  have h1 : Real.exp (-((d : ℝ) ^ 2 / 16)) ≤ 1 / (1 + (d : ℝ) ^ 2 / 16) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hden_pos hexp_ge
  have h2 : 1 / (1 + (d : ℝ) ^ 2 / 16) ≤ 32 / ((d : ℝ) * ((d : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hden_pos (mul_pos hd_pos hd1_pos)]
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    nlinarith
  have h3 : 32 / ((d : ℝ) * ((d : ℝ) + 1)) = 32 * (1 / (d : ℝ) - 1 / ((d : ℝ) + 1)) := by
    field_simp
    ring
  linarith

private lemma sum_exp_nat_sub_le (S : Finset ℕ) (m : ℕ) :
    ∑ n ∈ S, Real.exp (-((((m : ℝ) - (n : ℝ)) ^ 2) / 16)) ≤ 65 := by
  let g : ℕ → ℝ := fun n => Real.exp (-((((m : ℝ) - (n : ℝ)) ^ 2) / 16))
  let h : ℕ → ℝ := fun d => 32 * (1 / (d : ℝ) - 1 / ((d : ℝ) + 1))
  have hg_nn : ∀ n, 0 ≤ g n := fun _ => (Real.exp_pos _).le
  have hh_nn : ∀ d, 1 ≤ d → 0 ≤ h d := by
    intro d hd
    have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hle : 1 / ((d : ℝ) + 1) ≤ 1 / (d : ℝ) :=
      one_div_le_one_div_of_le hdp (by linarith)
    simp only [h]
    linarith
  have hsub : ∑ n ∈ S, g n ≤
      (if m ∈ S then g m else 0) + ∑ n ∈ S.filter (· < m), g n + ∑ n ∈ S.filter (m < ·), g n := by
    have h1 : ∑ n ∈ S, g n =
        ∑ n ∈ S.filter (· = m), g n + ∑ n ∈ S.filter (· ≠ m), g n := by
      rw [← Finset.sum_filter_add_sum_filter_not S (· = m) g]
    have h2 : ∑ n ∈ S.filter (· ≠ m), g n =
        ∑ n ∈ S.filter (· < m), g n + ∑ n ∈ S.filter (m < ·), g n := by
      rw [← Finset.sum_union]
      · congr 1
        ext n
        simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hn, hne⟩ => (lt_or_gt_of_ne hne).imp (fun h => ⟨hn, h⟩) (fun h => ⟨hn, h⟩),
          fun h => h.elim (fun ⟨hn, hlt⟩ => ⟨hn, hlt.ne⟩) (fun ⟨hn, hgt⟩ => ⟨hn, hgt.ne'⟩)⟩
      · rw [Finset.disjoint_left]
        intro n hnl hnr
        simp only [Finset.mem_filter] at hnl hnr
        omega
    have h3 : ∑ n ∈ S.filter (· = m), g n = if m ∈ S then g m else 0 := by
      by_cases hm : m ∈ S
      · rw [if_pos hm]
        have : S.filter (· = m) = {m} := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hm, h⟩⟩
        rw [this, Finset.sum_singleton]
      · rw [if_neg hm]
        have : S.filter (· = m) = ∅ := by
          ext n
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hn, rfl⟩
          exact hm hn
        rw [this, Finset.sum_empty]
    linarith
  have heq : (if m ∈ S then g m else 0) ≤ 1 := by
    split_ifs <;> simp [g]
  have hlt : ∑ n ∈ S.filter (· < m), g n ≤ 32 := by
    calc ∑ n ∈ S.filter (· < m), g n
        ≤ ∑ n ∈ S.filter (· < m), h (m - n) := by
          apply Finset.sum_le_sum
          intro n hn
          have hnm : n < m := (Finset.mem_filter.mp hn).2
          have hd : 1 ≤ m - n := by omega
          have hcast : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hnm.le
          simpa only [g, h, hcast] using exp_neg_sq_div_16_le (m - n) hd
      _ = ∑ d ∈ (S.filter (· < m)).image (fun n => m - n), h d := by
          rw [Finset.sum_image]
          intro x hx y hy hxy
          dsimp only at hxy
          have hx' : x < m := (Finset.mem_filter.mp hx).2
          have hy' : y < m := (Finset.mem_filter.mp hy).2
          omega
      _ ≤ ∑ d ∈ Finset.Icc 1 m, h d := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro d hd
            rcases Finset.mem_image.mp hd with ⟨n, hn, rfl⟩
            have hnm : n < m := (Finset.mem_filter.mp hn).2
            simp only [Finset.mem_Icc]
            omega
          · intro d hd _
            exact hh_nn d (Finset.mem_Icc.mp hd).1
      _ = 32 * ∑ d ∈ Finset.Icc 1 m, (1 / (d : ℝ) - 1 / ((d : ℝ) + 1)) := by
          simp only [h, ← Finset.mul_sum]
      _ ≤ 32 := by linarith [telescoping_inv_le_one m]
  have hgt : ∑ n ∈ S.filter (m < ·), g n ≤ 32 := by
    let K := S.sup id
    calc ∑ n ∈ S.filter (m < ·), g n
        ≤ ∑ n ∈ S.filter (m < ·), h (n - m) := by
          apply Finset.sum_le_sum
          intro n hn
          have hmn : m < n := (Finset.mem_filter.mp hn).2
          have hd : 1 ≤ n - m := by omega
          have hcast : ((n - m : ℕ) : ℝ) ^ 2 = ((m : ℝ) - (n : ℝ)) ^ 2 := by
            rw [Nat.cast_sub hmn.le]; ring
          simpa only [g, h, hcast] using exp_neg_sq_div_16_le (n - m) hd
      _ = ∑ d ∈ (S.filter (m < ·)).image (fun n => n - m), h d := by
          rw [Finset.sum_image]
          intro x hx y hy hxy
          dsimp only at hxy
          have hx' : m < x := (Finset.mem_filter.mp hx).2
          have hy' : m < y := (Finset.mem_filter.mp hy).2
          omega
      _ ≤ ∑ d ∈ Finset.Icc 1 K, h d := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro d hd
            rcases Finset.mem_image.mp hd with ⟨n, hn, rfl⟩
            have hnS : n ∈ S := (Finset.mem_filter.mp hn).1
            have hmn : m < n := (Finset.mem_filter.mp hn).2
            have hnK : n ≤ K := Finset.le_sup (f := id) hnS
            simp only [Finset.mem_Icc]
            omega
          · intro d hd _
            exact hh_nn d (Finset.mem_Icc.mp hd).1
      _ = 32 * ∑ d ∈ Finset.Icc 1 K, (1 / (d : ℝ) - 1 / ((d : ℝ) + 1)) := by
          simp only [h, ← Finset.mul_sum]
      _ ≤ 32 := by linarith [telescoping_inv_le_one K]
  linarith

private lemma abs_log_sub_ge {X : ℝ} (hX : 0 < X) {m n : ℝ}
    (hm1 : X ≤ m) (hm2 : m ≤ 2 * X) (hn1 : X ≤ n) (hn2 : n ≤ 2 * X) :
    |m - n| / (2 * X) ≤ |Real.log m - Real.log n| := by
  have hm : 0 < m := lt_of_lt_of_le hX hm1
  have hn : 0 < n := lt_of_lt_of_le hX hn1
  rcases le_total n m with hnm | hmn
  · have hlog : (m - n) / m ≤ Real.log m - Real.log n := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn hm)
      rw [Real.log_div hn.ne' hm.ne'] at h1
      have : 1 - n / m = (m - n) / m := by field_simp
      linarith
    have hdiv : (m - n) / (2 * X) ≤ (m - n) / m :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hnm) hm hm2
    rw [abs_of_nonneg (sub_nonneg.mpr hnm),
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hn hnm))]
    linarith
  · have hlog : (n - m) / n ≤ Real.log n - Real.log m := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hm hn)
      rw [Real.log_div hm.ne' hn.ne'] at h1
      have : 1 - m / n = (n - m) / n := by field_simp
      linarith
    have hdiv : (n - m) / (2 * X) ≤ (n - m) / n :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hmn) hn hn2
    rw [show |m - n| = n - m by rw [abs_of_nonpos (sub_nonpos.mpr hmn)]; ring,
        show |Real.log m - Real.log n| = Real.log n - Real.log m by
          rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hm hmn))]; ring]
    linarith

private lemma gaussian_fourier_eval {T : ℝ} (hT : 0 < T) (t₀ ω : ℝ) :
    ∫ t : ℝ, Complex.exp (-(((t - t₀) / T) ^ 2 : ℝ) - Complex.I * ω * t) =
      Complex.exp (-Complex.I * ω * t₀) *
        ((Real.pi * T ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-((ω * T) ^ 2 / 4 : ℝ)) := by
  let b : ℂ := ((1 / T ^ 2 : ℝ) : ℂ)
  have hb : 0 < b.re := by
    simp only [b, Complex.ofReal_re]
    positivity
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun t : ℝ => Complex.exp (-(((t - t₀) / T) ^ 2 : ℝ) - Complex.I * ω * t)) t₀
  rw [← hshift]
  have hrew : ∀ u : ℝ,
      Complex.exp (-(((u + t₀ - t₀) / T) ^ 2 : ℝ) - Complex.I * ω * ((u + t₀ : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ω * t₀) *
          (Complex.exp (Complex.I * (-ω : ℂ) * u) * Complex.exp (-b * (u : ℂ) ^ 2)) := by
    intro u
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [b]
    push_cast
    ring
  simp_rw [hrew, integral_const_mul, fourierIntegral_gaussian hb (-ω : ℂ)]
  have hb_div : (Real.pi : ℂ) / b = ((Real.pi * T ^ 2 : ℝ) : ℂ) := by
    simp only [b]
    push_cast
    have hTne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    field_simp
  have hexp_eq : -((-ω : ℂ) ^ 2) / (4 * b) = -(((ω * T) ^ 2 / 4 : ℝ) : ℂ) := by
    simp only [b]
    push_cast
    have hTne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    field_simp
  rw [hb_div, hexp_eq, ← mul_assoc]

private lemma gaussian_fourier_integrable {T : ℝ} (hT : 0 < T) (t₀ ω : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (-(((t - t₀) / T) ^ 2 : ℝ) - Complex.I * ω * t)) := by
  let b : ℂ := ((1 / T ^ 2 : ℝ) : ℂ)
  have hb : 0 < b.re := by
    simp only [b, Complex.ofReal_re]
    positivity
  have h1 : Integrable (fun u : ℝ =>
      Complex.exp (-b * (u : ℂ) ^ 2 + (-Complex.I * ω) * u + (-Complex.I * ω * t₀))) :=
    integrable_cexp_quadratic hb (-Complex.I * ω) (-Complex.I * ω * t₀)
  have h2 := h1.comp_sub_right t₀
  refine h2.congr (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  congr 1
  simp only [b]
  push_cast
  ring

private lemma gaussian_fourier_norm_eq {T : ℝ} (hT : 0 < T) (t₀ ω : ℝ) :
    ‖∫ t : ℝ, Complex.exp (-(((t - t₀) / T) ^ 2 : ℝ) - Complex.I * ω * t)‖ =
      Real.sqrt Real.pi * T * Real.exp (-((ω * T) ^ 2 / 4)) := by
  rw [gaussian_fourier_eval hT t₀ ω, norm_mul, norm_mul]
  have h1 : ‖Complex.exp (-Complex.I * ω * t₀)‖ = 1 := by
    have : -Complex.I * (ω : ℂ) * (t₀ : ℂ) = ((-(ω * t₀) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖((Real.pi * T ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)‖ = Real.sqrt Real.pi * T := by
    have hpos : (0 : ℝ) ≤ Real.pi * T ^ 2 := by positivity
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow hpos, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos _),
        ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hT.le]
  have h3 : ‖Complex.exp (-(((ω * T) ^ 2 / 4 : ℝ) : ℂ))‖ = Real.exp (-((ω * T) ^ 2 / 4)) := by
    rw [show -(((ω * T) ^ 2 / 4 : ℝ) : ℂ) = ((-((ω * T) ^ 2 / 4) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
  rw [h1, h2, h3, one_mul]

private lemma term_eq {t : ℝ} {n : ℕ} (hn : 0 < n) :
    (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) =
      (n : ℂ)⁻¹ * Complex.exp (-Complex.I * (Real.log n : ℂ) * t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnc_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Complex.cpow_def_of_ne_zero hnc_ne,
      show Complex.log (n : ℂ) = (Real.log n : ℂ) by exact (Complex.ofReal_log hn_pos.le).symm,
      show (Real.log n : ℂ) * -(1 + (t : ℂ) * Complex.I) =
        -((Real.log n : ℂ)) + (-Complex.I * (Real.log n : ℂ) * t) by ring,
      Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hn_pos,
      Complex.ofReal_natCast]

private lemma window_bound {X T : ℝ} (hX : 1 ≤ X) (hT : X ≤ T)
    (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (t₀ : ℝ) :
    let D : ℝ → ℂ := fun t =>
      ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    ∫ t in (t₀ - T / 2)..(t₀ + T / 2), ‖D t‖ ^ 2 ≤
      130 * Real.exp 1 * Real.sqrt Real.pi * (T / X) := by
  intro D
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T := lt_of_lt_of_le hX_pos hT
  set S : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊
  have hmem_pos : ∀ n ∈ S, 0 < n := by
    intro n hn
    have h1 : ⌈X⌉₊ ≤ n := (Finset.mem_Icc.mp hn).1
    have h2 : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have : X ≤ 0 := by simpa [h0] using Nat.le_ceil X
      linarith)
    omega
  have hmem_ge : ∀ n ∈ S, X ≤ (n : ℝ) := by
    intro n hn
    exact le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
  have hmem_le : ∀ n ∈ S, (n : ℝ) ≤ 2 * X := by
    intro n hn
    exact le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2) (Nat.floor_le (by linarith))
  have hcard : (S.card : ℝ) ≤ 2 * X := by
    have hsub : S ⊆ Finset.Icc 1 ⌊2 * X⌋₊ := by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨hmem_pos n hn, (Finset.mem_Icc.mp hn).2⟩
    have h1 : S.card ≤ ⌊2 * X⌋₊ := by
      simpa using Finset.card_le_card hsub
    exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (by linarith))
  let F : ℕ → ℕ → ℝ → ℂ := fun m n t =>
    (a m * starRingEnd ℂ (a n) * ((m : ℂ) * (n : ℂ))⁻¹) *
      Complex.exp (-(((t - t₀) / T) ^ 2 : ℝ) - Complex.I * (Real.log m - Real.log n : ℝ) * t)
  have hF_int : ∀ m n, Integrable (F m n) := fun m n =>
    (gaussian_fourier_integrable hT_pos t₀ (Real.log m - Real.log n)).const_mul _
  have hsum_int : Integrable (fun t : ℝ => ∑ m ∈ S, ∑ n ∈ S, F m n t) :=
    integrable_finsetSum S fun m _ => integrable_finsetSum S fun n _ => hF_int m n
  have hexpand : ∀ t : ℝ,
      (Real.exp (-((t - t₀) / T) ^ 2) * ‖D t‖ ^ 2 : ℝ) =
        (∑ m ∈ S, ∑ n ∈ S, F m n t).re := by
    intro t
    have hnorm : ((‖D t‖ ^ 2 : ℝ) : ℂ) = D t * starRingEnd ℂ (D t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hprod : D t * starRingEnd ℂ (D t) =
        ∑ m ∈ S, ∑ n ∈ S,
          (a m * starRingEnd ℂ (a n) * ((m : ℂ) * (n : ℂ))⁻¹) *
            Complex.exp (-Complex.I * (Real.log m - Real.log n : ℝ) * t) := by
      dsimp only [D]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [term_eq (hmem_pos m hm), term_eq (hmem_pos n hn), map_mul, map_mul, map_inv₀,
          Complex.conj_natCast, ← Complex.exp_conj]
      have hconj_exp :
          starRingEnd ℂ (-Complex.I * (Real.log n : ℂ) * (t : ℂ)) =
            Complex.I * (Real.log n : ℂ) * (t : ℂ) := by
        rw [map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
            neg_neg]
      rw [hconj_exp]
      have hmul_exp :
          Complex.exp (-Complex.I * (Real.log m : ℂ) * (t : ℂ)) *
            Complex.exp (Complex.I * (Real.log n : ℂ) * (t : ℂ)) =
            Complex.exp (-Complex.I * ((Real.log m - Real.log n : ℝ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc a m * ((m : ℂ)⁻¹ * Complex.exp (-Complex.I * (Real.log m : ℂ) * (t : ℂ))) *
              (starRingEnd ℂ (a n) *
                ((n : ℂ)⁻¹ * Complex.exp (Complex.I * (Real.log n : ℂ) * (t : ℂ))))
          = a m * starRingEnd ℂ (a n) * ((m : ℂ)⁻¹ * (n : ℂ)⁻¹) *
              (Complex.exp (-Complex.I * (Real.log m : ℂ) * (t : ℂ)) *
                Complex.exp (Complex.I * (Real.log n : ℂ) * (t : ℂ))) := by ring
        _ = a m * starRingEnd ℂ (a n) * ((m : ℂ) * (n : ℂ))⁻¹ *
              Complex.exp (-Complex.I * ((Real.log m - Real.log n : ℝ) : ℂ) * (t : ℂ)) := by
            rw [mul_inv, hmul_exp]
    have hfull : ((Real.exp (-((t - t₀) / T) ^ 2) * ‖D t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ S, ∑ n ∈ S, F m n t := by
      rw [Complex.ofReal_mul, hnorm, hprod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [F]
      rw [show Complex.exp (-(((t - t₀) / T) ^ 2 : ℝ) - Complex.I * (Real.log m - Real.log n : ℝ) * t) =
            Complex.exp ((-((t - t₀) / T) ^ 2 : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (Real.log m - Real.log n : ℝ) * t) by
            rw [← Complex.exp_add]; congr 1; push_cast; ring,
          ← Complex.ofReal_exp]
      ring
    simpa only [Complex.ofReal_re] using congrArg Complex.re hfull
  have hreal_int : Integrable (fun t : ℝ => Real.exp (-((t - t₀) / T) ^ 2) * ‖D t‖ ^ 2) := by
    refine (Complex.reCLM.integrable_comp hsum_int).congr (Filter.Eventually.of_forall fun t => ?_)
    exact (hexpand t).symm
  have hD_cont : Continuous D := by
    refine continuous_finsetSum S fun n hn => ?_
    refine continuous_const.mul ?_
    have : (fun t : ℝ => (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))) =
        fun t : ℝ => (n : ℂ)⁻¹ * Complex.exp (-Complex.I * (Real.log n : ℂ) * t) :=
      funext fun t => term_eq (hmem_pos n hn)
    rw [this]
    fun_prop
  have hgauss_le : ∫ t : ℝ, Real.exp (-((t - t₀) / T) ^ 2) * ‖D t‖ ^ 2 ≤
      130 * Real.sqrt Real.pi * (T / X) := by
    have hre : ∫ t : ℝ, Real.exp (-((t - t₀) / T) ^ 2) * ‖D t‖ ^ 2 =
        (∫ t : ℝ, ∑ m ∈ S, ∑ n ∈ S, F m n t).re := by
      simp_rw [hexpand]
      exact integral_re hsum_int
    rw [hre]
    calc (∫ t : ℝ, ∑ m ∈ S, ∑ n ∈ S, F m n t).re
        ≤ ‖∫ t : ℝ, ∑ m ∈ S, ∑ n ∈ S, F m n t‖ := Complex.re_le_norm _
      _ = ‖∑ m ∈ S, ∑ n ∈ S, ∫ t : ℝ, F m n t‖ := by
          congr 1
          rw [integral_finsetSum S fun m _ => integrable_finsetSum S fun n _ => hF_int m n]
          refine Finset.sum_congr rfl fun m _ => ?_
          exact integral_finsetSum S fun n _ => hF_int m n
      _ ≤ ∑ m ∈ S, ∑ n ∈ S, ‖∫ t : ℝ, F m n t‖ := by
          refine (norm_sum_le S _).trans ?_
          exact Finset.sum_le_sum fun m _ => norm_sum_le S _
      _ ≤ ∑ m ∈ S, ∑ n ∈ S,
            (Real.sqrt Real.pi * T / X ^ 2) *
              Real.exp (-((((m : ℝ) - (n : ℝ)) ^ 2) / 16)) := by
          refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
          dsimp only [F]
          rw [integral_const_mul, norm_mul, gaussian_fourier_norm_eq hT_pos t₀]
          have hcoeff : ‖a m * starRingEnd ℂ (a n) * ((m : ℂ) * (n : ℂ))⁻¹‖ ≤ 1 / X ^ 2 := by
            rw [norm_mul, norm_mul, Complex.norm_conj, norm_inv, norm_mul,
                Complex.norm_natCast, Complex.norm_natCast]
            have h1 : ‖a m‖ * ‖a n‖ ≤ 1 := by
              nlinarith [ha m, ha n, norm_nonneg (a m), norm_nonneg (a n)]
            have h2 : X ^ 2 ≤ (m : ℝ) * (n : ℝ) := by
              nlinarith [hmem_ge m hm, hmem_ge n hn]
            calc ‖a m‖ * ‖a n‖ * ((m : ℝ) * (n : ℝ))⁻¹
                ≤ 1 * ((m : ℝ) * (n : ℝ))⁻¹ := by
                  exact mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = 1 / ((m : ℝ) * (n : ℝ)) := by ring
              _ ≤ 1 / X ^ 2 := one_div_le_one_div_of_le (by positivity) h2
          have hexp_decay :
              Real.exp (-(((Real.log m - Real.log n) * T) ^ 2 / 4)) ≤
                Real.exp (-((((m : ℝ) - (n : ℝ)) ^ 2) / 16)) := by
            apply Real.exp_le_exp.mpr
            have hlog : |(m : ℝ) - (n : ℝ)| / (2 * X) ≤ |Real.log m - Real.log n| :=
              abs_log_sub_ge hX_pos (hmem_ge m hm) (hmem_le m hm) (hmem_ge n hn) (hmem_le n hn)
            have hlogT : |(m : ℝ) - (n : ℝ)| / 2 ≤ |(Real.log m - Real.log n) * T| := by
              rw [abs_mul, abs_of_pos hT_pos]
              have h1 : |(m : ℝ) - (n : ℝ)| / 2 = |(m : ℝ) - (n : ℝ)| / (2 * X) * X := by
                field_simp
              rw [h1]
              exact mul_le_mul hlog hT hX_pos.le (abs_nonneg _)
            have hsq : ((m : ℝ) - (n : ℝ)) ^ 2 / 4 ≤ ((Real.log m - Real.log n) * T) ^ 2 := by
              have := sq_le_sq.mpr (show |((m : ℝ) - (n : ℝ)) / 2| ≤ |(Real.log m - Real.log n) * T| by
                rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
              linarith [show (((m : ℝ) - (n : ℝ)) / 2) ^ 2 = ((m : ℝ) - (n : ℝ)) ^ 2 / 4 by ring]
            linarith
          calc ‖a m * starRingEnd ℂ (a n) * ((m : ℂ) * (n : ℂ))⁻¹‖ *
                  (Real.sqrt Real.pi * T *
                    Real.exp (-(((Real.log m - Real.log n) * T) ^ 2 / 4)))
              ≤ (1 / X ^ 2) *
                  (Real.sqrt Real.pi * T *
                    Real.exp (-((((m : ℝ) - (n : ℝ)) ^ 2) / 16))) := by
                refine mul_le_mul hcoeff ?_ (by positivity) (by positivity)
                exact mul_le_mul_of_nonneg_left hexp_decay (by positivity)
            _ = (Real.sqrt Real.pi * T / X ^ 2) *
                  Real.exp (-((((m : ℝ) - (n : ℝ)) ^ 2) / 16)) := by ring
      _ ≤ ∑ m ∈ S, (Real.sqrt Real.pi * T / X ^ 2) * 65 := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_exp_nat_sub_le S m) (by positivity)
      _ = (S.card : ℝ) * ((Real.sqrt Real.pi * T / X ^ 2) * 65) := by
          simp
      _ ≤ (2 * X) * ((Real.sqrt Real.pi * T / X ^ 2) * 65) := by
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 130 * Real.sqrt Real.pi * (T / X) := by
          field_simp
          ring
  have hle_interval : ∫ t in (t₀ - T / 2)..(t₀ + T / 2), ‖D t‖ ^ 2 ≤
      Real.exp 1 * ∫ t : ℝ, Real.exp (-((t - t₀) / T) ^ 2) * ‖D t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    calc ∫ t in Set.Ioc (t₀ - T / 2) (t₀ + T / 2), ‖D t‖ ^ 2
        ≤ ∫ t in Set.Ioc (t₀ - T / 2) (t₀ + T / 2),
            Real.exp 1 * (Real.exp (-((t - t₀) / T) ^ 2) * ‖D t‖ ^ 2) := by
          apply setIntegral_mono_on
          · exact (hD_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
          · exact (hreal_int.const_mul (Real.exp 1)).integrableOn
          · exact measurableSet_Ioc
          · intro t ht
            have h1 : t₀ - T / 2 < t := ht.1
            have h2 : t ≤ t₀ + T / 2 := ht.2
            have hsq : ((t - t₀) / T) ^ 2 ≤ 1 := by
              rw [div_pow, div_le_one (by positivity)]
              nlinarith
            have he : 1 ≤ Real.exp 1 * Real.exp (-((t - t₀) / T) ^ 2) := by
              rw [← Real.exp_add]
              exact Real.one_le_exp (by linarith)
            nlinarith [sq_nonneg ‖D t‖]
      _ ≤ ∫ t : ℝ, Real.exp 1 * (Real.exp (-((t - t₀) / T) ^ 2) * ‖D t‖ ^ 2) := by
          apply setIntegral_le_integral (hreal_int.const_mul (Real.exp 1))
          exact Filter.Eventually.of_forall fun t => by positivity
      _ = Real.exp 1 * ∫ t : ℝ, Real.exp (-((t - t₀) / T) ^ 2) * ‖D t‖ ^ 2 :=
          integral_const_mul _ _
  calc ∫ t in (t₀ - T / 2)..(t₀ + T / 2), ‖D t‖ ^ 2
      ≤ Real.exp 1 * ∫ t : ℝ, Real.exp (-((t - t₀) / T) ^ 2) * ‖D t‖ ^ 2 := hle_interval
    _ ≤ Real.exp 1 * (130 * Real.sqrt Real.pi * (T / X)) :=
        mul_le_mul_of_nonneg_left hgauss_le (Real.exp_pos 1).le
    _ = 130 * Real.exp 1 * Real.sqrt Real.pi * (T / X) := by ring

end ChowlaLiouvilleH3Proof

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  refine ⟨260 * Real.exp 1 * Real.sqrt Real.pi, by positivity, ?_⟩
  intro X h hX hh a ha D T hT
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T := lt_of_lt_of_le hX_pos hT
  have hh_pos : 0 < h := by linarith
  have hpos := ChowlaLiouvilleH3Proof.window_bound hX hT a ha (3 * T / 2)
  have hneg := ChowlaLiouvilleH3Proof.window_bound hX hT a ha (-(3 * T / 2))
  have hpos' : ∫ t in T..(2 * T), ‖D t‖ ^ 2 ≤
      130 * Real.exp 1 * Real.sqrt Real.pi * (T / X) := by
    convert hpos using 2 <;> ring
  have hneg' : ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2 ≤
      130 * Real.exp 1 * Real.sqrt Real.pi * (T / X) := by
    convert hneg using 2 <;> ring
  have hsum : (∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2 ≤
      260 * Real.exp 1 * Real.sqrt Real.pi * (T / X) := by
    linarith
  calc (X / (h * T)) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) + ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2)
      ≤ (X / (h * T)) * (260 * Real.exp 1 * Real.sqrt Real.pi * (T / X)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 260 * Real.exp 1 * Real.sqrt Real.pi / h := by
        field_simp
