import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction of mo-299508.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2 (critical gaps in [D, 2*D] near m^(3/10))
-- via Pandey approximate parametrization + Fejer-Erdos-Turan exponential sum reduction:
--   H1: Roth-Pandey monomial parametrization and fiber bound <= 2 mapping each critical pair
--       (d, d+a) to (r, k) with |psi(m, a, r, k) - z| <= m^(-1/20) for some integer z.
--   H2: Power-saving cancellation m^(-1/5000) for exponential sums of h * psi(m, a, r, k)
--       over r in [R_min, R_max] for all 1 <= h <= floor(m^(3/20000)).
-- main proves the Fejer-kernel Erdos-Turan inequality and combines H1 and H2 over all
-- k in [-K_max, K_max] and a in (A2, A3] to deduce the critical-gap bound m^(1/5 - 1/100000).

namespace OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

open Filter Real Finset
open scoped Topology

/-- Parametrization and fiber bound `<= 2` in the critical regime `a in (Delta/U, Delta*U]`. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    ∀ D : ℝ, (m : ℝ) ^ ((3 : ℝ) / 10 - 2 / 1000000) ≤ D →
      D ≤ (m : ℝ) ^ ((3 : ℝ) / 10 + 2 / 1000000) →
      ∀ a : ℕ, ⌊D / ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000))⌋₊ + 1 ≤ a →
        a ≤ ⌊D / (m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000)⌋₊ →
        (Set.ncard {d : ℕ | ⌈D⌉₊ ≤ d ∧ d ≤ ⌊2 * D⌋₊ ∧ d + a ≤ ⌊2 * D⌋₊ ∧
          (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ d ^ 2 ∣ n) ∧
          (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ (d + a) ^ 2 ∣ n)} : ℝ) ≤
        2 * ∑ k ∈ Finset.Icc (-(⌊(m : ℝ) ^ ((3 : ℝ) / 100000)⌋₊ : ℤ))
              (⌊(m : ℝ) ^ ((3 : ℝ) / 100000)⌋₊ : ℤ),
          (Set.ncard {r : ℕ | ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ))⌋₊ ≤ r ∧
            r ≤ ⌈2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)⌉₊ ∧
            ∃ z : ℤ, |((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4) - (a : ℝ) / 2 +
              ((a : ℝ) ^ (2 : ℕ) / (6 * (r : ℝ))) *
                (Int.fract (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4)) -
                  (k : ℝ)) - (z : ℝ)| ≤ (m : ℝ) ^ (-((1 : ℝ) / 20))} : ℝ)

/-- Exponential sum cancellation for the monomial bracket phase over `r` in the critical window. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    ∀ D : ℝ, (m : ℝ) ^ ((3 : ℝ) / 10 - 2 / 1000000) ≤ D →
      D ≤ (m : ℝ) ^ ((3 : ℝ) / 10 + 2 / 1000000) →
      ∀ a : ℕ, ⌊D / ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000))⌋₊ + 1 ≤ a →
        a ≤ ⌊D / (m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000)⌋₊ →
        ∀ k : ℤ, |k| ≤ (⌊(m : ℝ) ^ ((3 : ℝ) / 100000)⌋₊ : ℤ) →
          ∀ h : ℕ, 1 ≤ h → h ≤ ⌊(m : ℝ) ^ ((3 : ℝ) / 20000)⌋₊ →
            ‖∑ r ∈ Finset.Icc ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ))⌋₊
                ⌈2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)⌉₊,
              Complex.exp (2 * Real.pi * Complex.I *
                ((((h : ℝ) * (((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4) - (a : ℝ) / 2 +
                  ((a : ℝ) ^ (2 : ℕ) / (6 * (r : ℝ))) *
                    (Int.fract (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4)) -
                      (k : ℝ)))) : ℝ) : ℂ))‖ ≤
            (2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)) * (m : ℝ) ^ (-((1 : ℝ) / 5000))

lemma exp_two_pi_I_re (t : ℝ) :
    (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))).re = Real.cos (2 * Real.pi * t) := by
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma exp_two_pi_I_mul_conj (t s : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) *
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))) =
    Complex.exp (2 * Real.pi * Complex.I * ((t - s : ℝ) : ℂ)) := by
  rw [← Complex.exp_conj]
  have hc : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)) := by
    simp [map_mul, Complex.conj_ofReal, map_ofNat]
  rw [hc, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma fejer_norm_sq_eq (M : ℕ) (x : ℝ) :
    ‖∑ j ∈ Finset.range M, Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) * x : ℝ) : ℂ))‖ ^ 2 =
      (M : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (M - 1),
        ((M - h : ℕ) : ℝ) *
          (Complex.exp (2 * Real.pi * Complex.I * (((h : ℝ) * x : ℝ) : ℂ))).re := by
  set S : ℂ := ∑ j ∈ Finset.range M, Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) * x : ℝ) : ℂ))
  have hns : ‖S‖ ^ 2 = (S * starRingEnd ℂ S).re := by
    rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
    simp [Complex.ofReal_re]
  rw [hns]
  have hprod : S * starRingEnd ℂ S =
      ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        Complex.exp (2 * Real.pi * Complex.I * ((((j : ℝ) - (l : ℝ)) * x : ℝ) : ℂ)) := by
    dsimp only [S]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [exp_two_pi_I_mul_conj]
    congr 2; push_cast; ring
  rw [hprod, Complex.re_sum]
  simp_rw [Complex.re_sum, exp_two_pi_I_re]
  have hsplit : ∀ j ∈ Finset.range M,
      ∑ l ∈ Finset.range M, Real.cos (2 * Real.pi * (((j : ℝ) - (l : ℝ)) * x)) =
        1 + (∑ l ∈ Finset.range j, Real.cos (2 * Real.pi * (((j - l : ℕ) : ℝ) * x))) +
          (∑ l ∈ Finset.Ico (j + 1) M, Real.cos (2 * Real.pi * (((l - j : ℕ) : ℝ) * x))) := by
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    have hunion1 : Finset.range M = Finset.range j ∪ Finset.Ico j M := by
      ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj1 : Disjoint (Finset.range j) (Finset.Ico j M) := by
      rw [Finset.disjoint_iff_ne]
      intro a ha b hb
      have := Finset.mem_range.mp ha; have := Finset.mem_Ico.mp hb; omega
    have hunion2 : Finset.Ico j M = insert j (Finset.Ico (j + 1) M) := by
      ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : j ∉ Finset.Ico (j + 1) M := by simp
    rw [hunion1, Finset.sum_union hdisj1, hunion2, Finset.sum_insert hnotmem]
    have hdiag : Real.cos (2 * Real.pi * (((j : ℝ) - (j : ℝ)) * x)) = 1 := by simp
    have hlt_sum : ∑ l ∈ Finset.range j, Real.cos (2 * Real.pi * (((j : ℝ) - (l : ℝ)) * x)) =
        ∑ l ∈ Finset.range j, Real.cos (2 * Real.pi * (((j - l : ℕ) : ℝ) * x)) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Nat.cast_sub (Finset.mem_range.mp hl).le]
    have hgt_sum : ∑ l ∈ Finset.Ico (j + 1) M, Real.cos (2 * Real.pi * (((j : ℝ) - (l : ℝ)) * x)) =
        ∑ l ∈ Finset.Ico (j + 1) M, Real.cos (2 * Real.pi * (((l - j : ℕ) : ℝ) * x)) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hjl : j ≤ l := by have := (Finset.mem_Ico.mp hl).1; omega
      rw [Nat.cast_sub hjl, ← Real.cos_neg]; congr 1; ring
    rw [hdiag, hlt_sum, hgt_sum]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hones : ∑ _j ∈ Finset.range M, (1 : ℝ) = (M : ℝ) := by simp
  have hlower : ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range j,
        Real.cos (2 * Real.pi * (((j - l : ℕ) : ℝ) * x)) =
      ∑ h ∈ Finset.Icc 1 (M - 1), ((M - h : ℕ) : ℝ) * Real.cos (2 * Real.pi * ((h : ℝ) * x)) := by
    have h1 : ∀ j ∈ Finset.range M,
        ∑ l ∈ Finset.range j, Real.cos (2 * Real.pi * (((j - l : ℕ) : ℝ) * x)) =
        ∑ h ∈ Finset.Icc 1 (M - 1),
          if h ≤ j then Real.cos (2 * Real.pi * ((h : ℝ) * x)) else 0 := by
      intro j hj
      have hjM : j < M := Finset.mem_range.mp hj
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun l _ => j - l) ?_ ?_ ?_ ?_
      · intro l hl; have := Finset.mem_range.mp hl; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      · intro l1 hl1 l2 hl2 heq; have := Finset.mem_range.mp hl1; have := Finset.mem_range.mp hl2; omega
      · intro h hh; simp only [Finset.mem_filter, Finset.mem_Icc] at hh
        exact ⟨j - h, Finset.mem_range.mpr (by omega), by omega⟩
      · intro l _; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hhI := Finset.mem_Icc.mp hh
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt : (Finset.range M).filter (fun j => h ≤ j) = Finset.Ico h M := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfilt, Nat.card_Ico]
  have hupper : ∑ j ∈ Finset.range M, ∑ l ∈ Finset.Ico (j + 1) M,
        Real.cos (2 * Real.pi * (((l - j : ℕ) : ℝ) * x)) =
      ∑ h ∈ Finset.Icc 1 (M - 1), ((M - h : ℕ) : ℝ) * Real.cos (2 * Real.pi * ((h : ℝ) * x)) := by
    have h1 : ∀ j ∈ Finset.range M,
        ∑ l ∈ Finset.Ico (j + 1) M, Real.cos (2 * Real.pi * (((l - j : ℕ) : ℝ) * x)) =
        ∑ h ∈ Finset.Icc 1 (M - 1),
          if j + h < M then Real.cos (2 * Real.pi * ((h : ℝ) * x)) else 0 := by
      intro j hj
      have hjM : j < M := Finset.mem_range.mp hj
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun l _ => l - j) ?_ ?_ ?_ ?_
      · intro l hl; have := Finset.mem_Ico.mp hl; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      · intro l1 hl1 l2 hl2 heq; have := Finset.mem_Ico.mp hl1; have := Finset.mem_Ico.mp hl2; omega
      · intro h hh; simp only [Finset.mem_filter, Finset.mem_Icc] at hh
        exact ⟨j + h, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro l _; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hhI := Finset.mem_Icc.mp hh
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt : (Finset.range M).filter (fun j => j + h < M) = Finset.range (M - h) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, Finset.card_range]
  rw [hones, hlower, hupper]
  ring

lemma fejer_lower_of_near_int {M : ℕ} (hM : 1 ≤ M) {x : ℝ}
    (hx : ∃ z : ℤ, |x - (z : ℝ)| ≤ 1 / (6 * (M : ℝ))) :
    ((M : ℝ) ^ 2) / 4 ≤
      ‖∑ j ∈ Finset.range M, Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) * x : ℝ) : ℂ))‖ ^ 2 := by
  rcases hx with ⟨z, hz⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hre : (M : ℝ) / 2 ≤
      (∑ j ∈ Finset.range M, Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) * x : ℝ) : ℂ))).re := by
    rw [Complex.re_sum]
    calc (M : ℝ) / 2 = ∑ _j ∈ Finset.range M, ((1 : ℝ) / 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ Finset.range M,
            (Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) * x : ℝ) : ℂ))).re := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [exp_two_pi_I_re]
          have hj_le : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
          have hshift : 2 * Real.pi * ((j : ℝ) * x) =
              2 * Real.pi * ((j : ℝ) * (x - (z : ℝ))) + ((j : ℤ) * z : ℤ) * (2 * Real.pi) := by
            push_cast; ring
          rw [hshift, Real.cos_add_int_mul_two_pi]
          have habs : |2 * Real.pi * ((j : ℝ) * (x - (z : ℝ)))| ≤ Real.pi / 3 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos Real.pi_pos, abs_of_nonneg (Nat.cast_nonneg j)]
            have h1 : (j : ℝ) * |x - (z : ℝ)| ≤ (M : ℝ) * (1 / (6 * (M : ℝ))) :=
              mul_le_mul hj_le hz (abs_nonneg _) hM_pos.le
            have h2 : (M : ℝ) * (1 / (6 * (M : ℝ))) = 1 / 6 := by field_simp [hM_pos.ne']
            have h3 : (j : ℝ) * |x - (z : ℝ)| ≤ 1 / 6 := by linarith
            have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * Real.pi)
            linarith
          have hcos_ge : Real.cos (Real.pi / 3) ≤ Real.cos |2 * Real.pi * ((j : ℝ) * (x - (z : ℝ)))| :=
            Real.strictAntiOn_cos.antitoneOn
              ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
              ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
          rw [Real.cos_abs, Real.cos_pi_div_three] at hcos_ge
          exact hcos_ge
  have hnorm_ge : (M : ℝ) / 2 ≤
      ‖∑ j ∈ Finset.range M, Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) * x : ℝ) : ℂ))‖ :=
    hre.trans (Complex.re_le_norm _)
  have hsq := pow_le_pow_left₀ (by positivity) hnorm_ge 2
  linarith

lemma fejer_erdos_turan {I : Finset ℕ} {f : ℕ → ℝ} {M : ℕ} (hM : 1 ≤ M) :
    letI := Classical.decPred (fun r : ℕ => ∃ z : ℤ, |f r - (z : ℝ)| ≤ 1 / (6 * (M : ℝ)))
    ((I.filter (fun r => ∃ z : ℤ, |f r - (z : ℝ)| ≤ 1 / (6 * (M : ℝ)))).card : ℝ) ≤
      4 * (I.card : ℝ) / (M : ℝ) +
        (8 / (M : ℝ)) * ∑ h ∈ Finset.Icc 1 (M - 1),
          ‖∑ r ∈ I, Complex.exp (2 * Real.pi * Complex.I * ((((h : ℝ) * f r) : ℝ) : ℂ))‖ := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set B := I.filter (fun r => ∃ z : ℤ, |f r - (z : ℝ)| ≤ 1 / (6 * (M : ℝ)))
  have hlo : (B.card : ℝ) * ((M : ℝ) ^ 2 / 4) ≤
      ∑ r ∈ I, ‖∑ j ∈ Finset.range M,
        Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) * f r : ℝ) : ℂ))‖ ^ 2 := by
    calc (B.card : ℝ) * ((M : ℝ) ^ 2 / 4)
        = ∑ _r ∈ B, ((M : ℝ) ^ 2 / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ B, ‖∑ j ∈ Finset.range M,
            Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) * f r : ℝ) : ℂ))‖ ^ 2 :=
          Finset.sum_le_sum fun r hr => fejer_lower_of_near_int hM (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r ∈ I, ‖∑ j ∈ Finset.range M,
            Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) * f r : ℝ) : ℂ))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hhi : ∑ r ∈ I, ‖∑ j ∈ Finset.range M,
        Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) * f r : ℝ) : ℂ))‖ ^ 2 ≤
      (I.card : ℝ) * (M : ℝ) +
        2 * (M : ℝ) * ∑ h ∈ Finset.Icc 1 (M - 1),
          ‖∑ r ∈ I, Complex.exp (2 * Real.pi * Complex.I * ((((h : ℝ) * f r) : ℝ) : ℂ))‖ := by
    simp_rw [fejer_norm_sq_eq]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm]
    have hsum_le : ∑ h ∈ Finset.Icc 1 (M - 1), ∑ r ∈ I,
          ((M - h : ℕ) : ℝ) *
            (Complex.exp (2 * Real.pi * Complex.I * (((h : ℝ) * f r : ℝ) : ℂ))).re ≤
        (M : ℝ) * ∑ h ∈ Finset.Icc 1 (M - 1),
          ‖∑ r ∈ I, Complex.exp (2 * Real.pi * Complex.I * ((((h : ℝ) * f r) : ℝ) : ℂ))‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun h hh => ?_
      rw [← Finset.mul_sum, ← Complex.re_sum]
      have hMh_le : ((M - h : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M h
      have hre_le : (∑ r ∈ I, Complex.exp (2 * Real.pi * Complex.I * (((h : ℝ) * f r : ℝ) : ℂ))).re ≤
          ‖∑ r ∈ I, Complex.exp (2 * Real.pi * Complex.I * ((((h : ℝ) * f r) : ℝ) : ℂ))‖ :=
        Complex.re_le_norm _
      exact (mul_le_mul_of_nonneg_left hre_le (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hMh_le (norm_nonneg _))
    linarith
  have hcomb := hlo.trans hhi
  have hdiv := div_le_div_of_nonneg_right hcomb (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 2 / 4)
  have hlhs : (B.card : ℝ) * ((M : ℝ) ^ 2 / 4) / ((M : ℝ) ^ 2 / 4) = (B.card : ℝ) := by
    field_simp [hM_pos.ne']
  have hrhs : ((I.card : ℝ) * (M : ℝ) +
      2 * (M : ℝ) * ∑ h ∈ Finset.Icc 1 (M - 1),
        ‖∑ r ∈ I, Complex.exp (2 * Real.pi * Complex.I * ((((h : ℝ) * f r) : ℝ) : ℂ))‖) /
      ((M : ℝ) ^ 2 / 4) =
      4 * (I.card : ℝ) / (M : ℝ) +
        (8 / (M : ℝ)) * ∑ h ∈ Finset.Icc 1 (M - 1),
          ‖∑ r ∈ I, Complex.exp (2 * Real.pi * Complex.I * ((((h : ℝ) * f r) : ℝ) : ℂ))‖ := by
    field_simp [hM_pos.ne']; ring
  linarith

lemma eventually_rpow_le_mul_rpow {p q c : ℝ} (hpq : p < q) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ p ≤ c * (m : ℝ) ^ q := by
  have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ (q - p)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hpq)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), h1.eventually (eventually_ge_atTop (1 / c))] with m hm hge
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmul : (m : ℝ) ^ p * (m : ℝ) ^ (q - p) = (m : ℝ) ^ q := by
    rw [← Real.rpow_add hm_pos, add_sub_cancel]
  have h2 : (m : ℝ) ^ p * (1 / c) ≤ (m : ℝ) ^ p * (m : ℝ) ^ (q - p) :=
    mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg hm_pos.le _)
  rw [hmul] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  have hlhs : c * ((m : ℝ) ^ p * (1 / c)) = (m : ℝ) ^ p := by field_simp [hc.ne']
  linarith

theorem main : H1 → H2 → OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2
  unfold OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2
  have eM0 := eventually_rpow_le_mul_rpow (p := (3 : ℝ) / 20000) (q := (1 : ℝ) / 20)
    (c := 1 / 12) (by norm_num) (by norm_num)
  have eK := eventually_rpow_le_mul_rpow (p := 0) (q := (3 : ℝ) / 100000)
    (c := 1) (by norm_num) (by norm_num)
  have eR := eventually_rpow_le_mul_rpow (p := 0) (q := (1 : ℝ) / 10 - 5 / 100000)
    (c := 1 / 4) (by norm_num) (by norm_num)
  have eFinal := eventually_rpow_le_mul_rpow (p := (1 : ℝ) / 5 - 8 / 100000)
    (q := (1 : ℝ) / 5 - 1 / 100000) (c := 1 / 300) (by norm_num) (by norm_num)
  have eM1 := eventually_rpow_le_mul_rpow (p := 0) (q := (3 : ℝ) / 20000)
    (c := 1 / 2) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop (10 : ℕ), h1, h2, eM0, eK, eR, eFinal, eM1] with
    m hm h1m h2m hM0_le hK_ge hR_ge hFinal hM1_ge
  intro D hD_lo hD_hi
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
  set U : ℝ := (m : ℝ) ^ ((1 : ℝ) / 100000)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hU_pos : 0 < U := Real.rpow_pos_of_pos hm_pos _
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.rpow_pos_of_pos hm_pos _) hD_lo
  set A2 : ℕ := ⌊D / (H * U)⌋₊
  set A3 : ℕ := ⌊D / H * U⌋₊
  set Kmax : ℕ := ⌊(m : ℝ) ^ ((3 : ℝ) / 100000)⌋₊
  set M0 : ℕ := ⌊(m : ℝ) ^ ((3 : ℝ) / 20000)⌋₊ + 1
  have hM0_ge1 : 1 ≤ M0 := by omega
  have hM0_rpos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast hM0_ge1
  have hM0_ge_pow : (m : ℝ) ^ ((3 : ℝ) / 20000) ≤ (M0 : ℝ) := by
    have := Nat.lt_floor_add_one ((m : ℝ) ^ ((3 : ℝ) / 20000))
    push_cast [M0]; linarith
  have hM0_le_2pow : (M0 : ℝ) ≤ 2 * (m : ℝ) ^ ((3 : ℝ) / 20000) := by
    have hfl := Nat.floor_le (Real.rpow_nonneg hm_pos.le ((3 : ℝ) / 20000))
    rw [Real.rpow_zero] at hM1_ge
    push_cast [M0]; linarith
  have htol : (m : ℝ) ^ (-((1 : ℝ) / 20)) ≤ 1 / (6 * (M0 : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 6 * (M0 : ℝ) ≤ 12 * (m : ℝ) ^ ((3 : ℝ) / 20000) := by linarith
    have h2 : 12 * (m : ℝ) ^ ((3 : ℝ) / 20000) ≤ (m : ℝ) ^ ((1 : ℝ) / 20) := by linarith
    have h3 : (m : ℝ) ^ (-((1 : ℝ) / 20)) * (6 * (M0 : ℝ)) ≤
        (m : ℝ) ^ (-((1 : ℝ) / 20)) * (m : ℝ) ^ ((1 : ℝ) / 20) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg hm_pos.le _)
    rw [← Real.rpow_add hm_pos] at h3
    norm_num at h3
    exact h3
  have hKcard : ((Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ)).card : ℝ) ≤
      3 * (m : ℝ) ^ ((3 : ℝ) / 100000) := by
    have hc : (Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ)).card = 2 * Kmax + 1 := by
      rw [Int.card_Icc]; omega
    rw [hc]
    have hfl : (Kmax : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / 100000) :=
      Nat.floor_le (Real.rpow_nonneg hm_pos.le _)
    rw [Real.rpow_zero] at hK_ge
    push_cast; linarith
  have ha_bound : ∀ a ∈ Finset.Icc (A2 + 1) A3,
      (Set.ncard {d : ℕ | ⌈D⌉₊ ≤ d ∧ d ≤ ⌊2 * D⌋₊ ∧ d + a ≤ ⌊2 * D⌋₊ ∧
        (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ d ^ 2 ∣ n) ∧
        (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ (d + a) ^ 2 ∣ n)} : ℝ) ≤
      120 * (2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)) *
        (m : ℝ) ^ ((3 : ℝ) / 100000 - 3 / 20000) := by
    intro a ha
    have haI := Finset.mem_Icc.mp ha
    have h1a := h1m D hD_lo hD_hi a haI.1 haI.2
    set Rmin : ℕ := ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ))⌋₊
    set RmaxR : ℝ := 2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)
    set Rmax : ℕ := ⌈RmaxR⌉₊
    set I : Finset ℕ := Finset.Icc Rmin Rmax
    let psiF : ℤ → ℕ → ℝ := fun k r =>
      ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4) - (a : ℝ) / 2 +
        ((a : ℝ) ^ (2 : ℕ) / (6 * (r : ℝ))) *
          (Int.fract (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4)) -
            (k : ℝ))
    have ha_ge : D / (H * U) ≤ (a : ℝ) := by
      have hlt := Nat.lt_floor_add_one (D / (H * U))
      have hcast : ((A2 + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast haI.1
      push_cast [A2] at hcast; linarith
    have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by positivity) ha_ge
    have hRmax_ge2 : (2 : ℝ) ≤ RmaxR := by
      have ha_lo_pow : (m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000) ≤ (a : ℝ) := by
        have h1 : (m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000) =
            (m : ℝ) ^ ((3 : ℝ) / 10 - 2 / 1000000) / (H * U) := by
          dsimp only [H, U]
          rw [← Real.rpow_add hm_pos, eq_div_iff (by positivity), ← Real.rpow_add hm_pos]
          congr 1; norm_num
        rw [h1]
        exact (div_le_div_of_nonneg_right hD_lo (by positivity)).trans ha_ge
      have hD4_le : D ^ (4 : ℕ) ≤ (m : ℝ) ^ ((12 : ℝ) / 10 + 8 / 1000000) := by
        calc D ^ (4 : ℕ) ≤ ((m : ℝ) ^ ((3 : ℝ) / 10 + 2 / 1000000)) ^ (4 : ℕ) :=
              pow_le_pow_left₀ hD_pos.le hD_hi 4
          _ = (m : ℝ) ^ (((3 : ℝ) / 10 + 2 / 1000000) * ((4 : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
          _ = (m : ℝ) ^ ((12 : ℝ) / 10 + 8 / 1000000) := by congr 1; push_cast; norm_num
      have ha3_ge : (m : ℝ) ^ ((3 : ℝ) / 10 - 36 / 1000000) ≤ (a : ℝ) ^ (3 : ℕ) := by
        calc (m : ℝ) ^ ((3 : ℝ) / 10 - 36 / 1000000)
            = (m : ℝ) ^ (((1 : ℝ) / 10 - 12 / 1000000) * ((3 : ℕ) : ℝ)) := by congr 1; push_cast; norm_num
          _ = ((m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000)) ^ (3 : ℕ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
          _ ≤ (a : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) ha_lo_pow 3
      have hR_lo : 2 * (m : ℝ) ^ ((1 : ℝ) / 10 - 5 / 100000) ≤ RmaxR := by
        dsimp only [RmaxR]
        rw [le_div_iff₀ (pow_pos hD_pos 4)]
        have hnum : (m : ℝ) ^ ((13 : ℝ) / 10 - 36 / 1000000) ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) := by
          have : (m : ℝ) ^ ((13 : ℝ) / 10 - 36 / 1000000) =
              (m : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 10 - 36 / 1000000) := by
            rw [show ((13 : ℝ) / 10 - 36 / 1000000) = 1 + ((3 : ℝ) / 10 - 36 / 1000000) by norm_num,
              Real.rpow_add hm_pos, Real.rpow_one]
          rw [this]
          exact mul_le_mul_of_nonneg_left ha3_ge hm_pos.le
        have hpow : (m : ℝ) ^ ((1 : ℝ) / 10 - 5 / 100000) * D ^ (4 : ℕ) ≤
            (m : ℝ) ^ ((13 : ℝ) / 10 - 36 / 1000000) := by
          calc (m : ℝ) ^ ((1 : ℝ) / 10 - 5 / 100000) * D ^ (4 : ℕ)
              ≤ (m : ℝ) ^ ((1 : ℝ) / 10 - 5 / 100000) * (m : ℝ) ^ ((12 : ℝ) / 10 + 8 / 1000000) :=
                mul_le_mul_of_nonneg_left hD4_le (by positivity)
            _ = (m : ℝ) ^ ((13 : ℝ) / 10 - 42 / 1000000) := by
                rw [← Real.rpow_add hm_pos]; congr 1; norm_num
            _ ≤ (m : ℝ) ^ ((13 : ℝ) / 10 - 36 / 1000000) :=
                Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
        linarith
      rw [Real.rpow_zero] at hR_ge
      linarith
    have hI_card : (I.card : ℝ) ≤ 2 * RmaxR := by
      have h1 : I.card ≤ Rmax + 1 := by dsimp only [I]; rw [Nat.card_Icc]; omega
      have h2 : (I.card : ℝ) ≤ (Rmax : ℝ) + 1 := by exact_mod_cast h1
      have h3 : (Rmax : ℝ) < RmaxR + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hk_term : ∀ k ∈ Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ),
        (Set.ncard {r : ℕ | Rmin ≤ r ∧ r ≤ Rmax ∧
          ∃ z : ℤ, |psiF k r - (z : ℝ)| ≤ (m : ℝ) ^ (-((1 : ℝ) / 20))} : ℝ) ≤
        20 * RmaxR * (m : ℝ) ^ (-((3 : ℝ) / 20000)) := by
      intro k hk
      classical
      have hk_abs : |k| ≤ (Kmax : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
      set B_set := {r : ℕ | Rmin ≤ r ∧ r ≤ Rmax ∧
        ∃ z : ℤ, |psiF k r - (z : ℝ)| ≤ (m : ℝ) ^ (-((1 : ℝ) / 20))}
      set B_fin := I.filter (fun r => ∃ z : ℤ, |psiF k r - (z : ℝ)| ≤ 1 / (6 * (M0 : ℝ)))
      have hsub : B_set ⊆ (B_fin : Set ℕ) := by
        intro r hr
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_Icc.mpr ⟨hr.1, hr.2.1⟩, ?_⟩
        rcases hr.2.2 with ⟨z, hz⟩
        exact ⟨z, hz.trans htol⟩
      have hnc : (B_set.ncard : ℝ) ≤ (B_fin.card : ℝ) := by
        have := (Set.ncard_le_ncard hsub B_fin.finite_toSet).trans (Set.ncard_coe_finset B_fin).le
        exact_mod_cast this
      have hfejer := fejer_erdos_turan (I := I) (f := psiF k) hM0_ge1
      have hmain_term : 4 * (I.card : ℝ) / (M0 : ℝ) ≤ 8 * RmaxR * (m : ℝ) ^ (-((3 : ℝ) / 20000)) := by
        have h1 : 4 * (I.card : ℝ) / (M0 : ℝ) ≤ 8 * RmaxR / (m : ℝ) ^ ((3 : ℝ) / 20000) := by
          calc 4 * (I.card : ℝ) / (M0 : ℝ)
              ≤ 4 * (2 * RmaxR) / (M0 : ℝ) := div_le_div_of_nonneg_right (by linarith) hM0_rpos.le
            _ ≤ 8 * RmaxR / (m : ℝ) ^ ((3 : ℝ) / 20000) := by
                rw [show 4 * (2 * RmaxR) = 8 * RmaxR by ring]
                exact div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 * RmaxR)
                  (Real.rpow_pos_of_pos hm_pos _) hM0_ge_pow
        have hrew : 8 * RmaxR / (m : ℝ) ^ ((3 : ℝ) / 20000) =
            8 * RmaxR * (m : ℝ) ^ (-((3 : ℝ) / 20000)) := by
          rw [div_eq_mul_inv, Real.rpow_neg hm_pos.le]
        linarith
      have herr_term : (8 / (M0 : ℝ)) * ∑ h ∈ Finset.Icc 1 (M0 - 1),
            ‖∑ r ∈ I, Complex.exp (2 * Real.pi * Complex.I * ((((h : ℝ) * psiF k r) : ℝ) : ℂ))‖ ≤
          8 * RmaxR * (m : ℝ) ^ (-((3 : ℝ) / 20000)) := by
        have hsum_le : ∑ h ∈ Finset.Icc 1 (M0 - 1),
              ‖∑ r ∈ I, Complex.exp (2 * Real.pi * Complex.I * ((((h : ℝ) * psiF k r) : ℝ) : ℂ))‖ ≤
            ∑ _h ∈ Finset.Icc 1 (M0 - 1), RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hhI := Finset.mem_Icc.mp hh
          have hh_le : h ≤ ⌊(m : ℝ) ^ ((3 : ℝ) / 20000)⌋₊ := by
            have := hhI.2; dsimp only [M0] at this; omega
          exact h2m D hD_lo hD_hi a haI.1 haI.2 k hk_abs h hhI.1 hh_le
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum_le
        have hcard_le : ((M0 - 1 + 1 - 1 : ℕ) : ℝ) ≤ (M0 : ℝ) := by
          exact_mod_cast (by omega : M0 - 1 + 1 - 1 ≤ M0)
        have hmul : (8 / (M0 : ℝ)) * ∑ h ∈ Finset.Icc 1 (M0 - 1),
              ‖∑ r ∈ I, Complex.exp (2 * Real.pi * Complex.I * ((((h : ℝ) * psiF k r) : ℝ) : ℂ))‖ ≤
            8 * RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
          have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 8 / (M0 : ℝ))
          have h2 : (8 / (M0 : ℝ)) * (((M0 - 1 + 1 - 1 : ℕ) : ℝ) *
              (RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)))) ≤
              (8 / (M0 : ℝ)) * ((M0 : ℝ) * (RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le (by positivity))
              (by positivity)
          have h3 : (8 / (M0 : ℝ)) * ((M0 : ℝ) * (RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)))) =
              8 * RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
            field_simp [hM0_rpos.ne']
          linarith
        have hpow_le : (m : ℝ) ^ (-((1 : ℝ) / 5000)) ≤ (m : ℝ) ^ (-((3 : ℝ) / 20000)) :=
          Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
        have h4 := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 8 * RmaxR)
        linarith
      have hfejer' : (B_fin.card : ℝ) ≤
          4 * (I.card : ℝ) / (M0 : ℝ) +
            (8 / (M0 : ℝ)) * ∑ h ∈ Finset.Icc 1 (M0 - 1),
              ‖∑ r ∈ I, Complex.exp (2 * Real.pi * Complex.I * ((((h : ℝ) * psiF k r) : ℝ) : ℂ))‖ := by
        simpa only [B_fin] using hfejer
      linarith
    have hsum_k : ∑ k ∈ Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ),
        (Set.ncard {r : ℕ | Rmin ≤ r ∧ r ≤ Rmax ∧
          ∃ z : ℤ, |psiF k r - (z : ℝ)| ≤ (m : ℝ) ^ (-((1 : ℝ) / 20))} : ℝ) ≤
        60 * RmaxR * (m : ℝ) ^ ((3 : ℝ) / 100000 - 3 / 20000) := by
      calc ∑ k ∈ Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ),
              (Set.ncard {r : ℕ | Rmin ≤ r ∧ r ≤ Rmax ∧
                ∃ z : ℤ, |psiF k r - (z : ℝ)| ≤ (m : ℝ) ^ (-((1 : ℝ) / 20))} : ℝ)
          ≤ ∑ _k ∈ Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ),
              20 * RmaxR * (m : ℝ) ^ (-((3 : ℝ) / 20000)) :=
            Finset.sum_le_sum hk_term
        _ = ((Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ)).card : ℝ) *
              (20 * RmaxR * (m : ℝ) ^ (-((3 : ℝ) / 20000))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * (m : ℝ) ^ ((3 : ℝ) / 100000)) *
              (20 * RmaxR * (m : ℝ) ^ (-((3 : ℝ) / 20000))) :=
            mul_le_mul_of_nonneg_right hKcard (by positivity)
        _ = 60 * RmaxR * ((m : ℝ) ^ ((3 : ℝ) / 100000) * (m : ℝ) ^ (-((3 : ℝ) / 20000))) := by ring
        _ = 60 * RmaxR * (m : ℝ) ^ ((3 : ℝ) / 100000 - 3 / 20000) := by
            rw [← Real.rpow_add hm_pos, sub_eq_add_neg]
    dsimp only [psiF] at hsum_k
    dsimp only [H] at h1a
    linarith
  have hsum_all : ∑ a ∈ Finset.Icc (A2 + 1) A3,
      (Set.ncard {d : ℕ | ⌈D⌉₊ ≤ d ∧ d ≤ ⌊2 * D⌋₊ ∧ d + a ≤ ⌊2 * D⌋₊ ∧
        (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ d ^ 2 ∣ n) ∧
        (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ (d + a) ^ 2 ∣ n)} : ℝ) ≤
      240 * (m : ℝ) ^ ((1 : ℝ) / 5 - 8 / 100000) := by
    have h1 := Finset.sum_le_sum ha_bound
    have ha_max : ∀ a ∈ Finset.Icc (A2 + 1) A3,
        120 * (2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)) *
          (m : ℝ) ^ ((3 : ℝ) / 100000 - 3 / 20000) ≤
        120 * (2 * (m : ℝ) * (D / H * U) ^ (3 : ℕ) / D ^ (4 : ℕ)) *
          (m : ℝ) ^ ((3 : ℝ) / 100000 - 3 / 20000) := by
      intro a ha
      have ha_le : (a : ℝ) ≤ D / H * U :=
        (by exact_mod_cast (Finset.mem_Icc.mp ha).2 : (a : ℝ) ≤ (A3 : ℝ)).trans
          (Nat.floor_le (by positivity))
      gcongr
    have h2 := h1.trans (Finset.sum_le_sum ha_max)
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hcard_a : ((Finset.Icc (A2 + 1) A3).card : ℝ) ≤ D / H * U := by
      have hc : (Finset.Icc (A2 + 1) A3).card ≤ A3 := by rw [Nat.card_Icc]; omega
      exact (by exact_mod_cast hc : ((Finset.Icc (A2 + 1) A3).card : ℝ) ≤ (A3 : ℝ)).trans
        (Nat.floor_le (by positivity))
    have h3 : ((Finset.Icc (A2 + 1) A3).card : ℝ) *
        (120 * (2 * (m : ℝ) * (D / H * U) ^ (3 : ℕ) / D ^ (4 : ℕ)) *
          (m : ℝ) ^ ((3 : ℝ) / 100000 - 3 / 20000)) ≤
        (D / H * U) *
        (120 * (2 * (m : ℝ) * (D / H * U) ^ (3 : ℕ) / D ^ (4 : ℕ)) *
          (m : ℝ) ^ ((3 : ℝ) / 100000 - 3 / 20000)) :=
      mul_le_mul_of_nonneg_right hcard_a (by positivity)
    have hsimp : (D / H * U) *
        (120 * (2 * (m : ℝ) * (D / H * U) ^ (3 : ℕ) / D ^ (4 : ℕ)) *
          (m : ℝ) ^ ((3 : ℝ) / 100000 - 3 / 20000)) =
        240 * (m : ℝ) ^ ((1 : ℝ) / 5 - 8 / 100000) := by
      have hH5 : H ^ (5 : ℕ) = (m : ℝ) := by
        dsimp only [H]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
      have hU4 : U ^ (4 : ℕ) = (m : ℝ) ^ ((4 : ℝ) / 100000) := by
        dsimp only [U]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
      have hfrac : (D / H * U) * (2 * (m : ℝ) * (D / H * U) ^ (3 : ℕ) / D ^ (4 : ℕ)) =
          2 * H * U ^ (4 : ℕ) := by
        rw [← hH5]; field_simp [hH_pos.ne', hD_pos.ne']
      calc (D / H * U) *
            (120 * (2 * (m : ℝ) * (D / H * U) ^ (3 : ℕ) / D ^ (4 : ℕ)) *
              (m : ℝ) ^ ((3 : ℝ) / 100000 - 3 / 20000))
          = 120 * ((D / H * U) * (2 * (m : ℝ) * (D / H * U) ^ (3 : ℕ) / D ^ (4 : ℕ))) *
              (m : ℝ) ^ ((3 : ℝ) / 100000 - 3 / 20000) := by ring
        _ = 120 * (2 * H * U ^ (4 : ℕ)) * (m : ℝ) ^ ((3 : ℝ) / 100000 - 3 / 20000) := by
            rw [hfrac]
        _ = 240 * ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((4 : ℝ) / 100000) *
              (m : ℝ) ^ ((3 : ℝ) / 100000 - 3 / 20000)) := by
            rw [hU4]; dsimp only [H]; ring
        _ = 240 * (m : ℝ) ^ ((1 : ℝ) / 5 - 8 / 100000) := by
            rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]; congr 2; norm_num
    linarith
  have h240 : 240 * (m : ℝ) ^ ((1 : ℝ) / 5 - 8 / 100000) ≤
      (m : ℝ) ^ ((1 : ℝ) / 5 - 1 / 100000) := by
    have : 240 * (m : ℝ) ^ ((1 : ℝ) / 5 - 8 / 100000) ≤
        300 * (m : ℝ) ^ ((1 : ℝ) / 5 - 8 / 100000) := by
      have : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 5 - 8 / 100000) := by positivity
      linarith
    linarith
  exact hsum_all.trans h240

end OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
